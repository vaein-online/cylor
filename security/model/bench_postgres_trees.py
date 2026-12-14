"""Paired service builds on fresh PostgreSQL 17 primaries (Linux, opt-in)."""
import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import secrets
import shutil
import tempfile
import time

import bench_postgres as pgbench
import bench_reference as ref
import cylor
from history import History
from test_postgres import BIN, Cluster, FACTS, ask, line

CASES = {name: params for name, params in pgbench.STANDARD.items() if name.startswith("sign-")}
EXECUTABLES = ("checkService", "cylorRef")
DEFAULT = pgbench.DEFAULT / "trees"


@contextmanager
def snapshot():
    """All service restarts and offline checks use the two files we hash."""
    original = ref.BIN
    DEFAULT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=DEFAULT) as tmp:
        for directory, name in zip((BIN, original), EXECUTABLES):
            shutil.copy2(directory / name, tmp)
        ref.BIN = Path(tmp)
        try:
            yield
        finally:
            ref.BIN = original


def placement(siblings, fast, requested, pg_cpu):
    """Reserve whole physical cores even on hosts with SMT."""
    free = set(siblings)
    if any(cpu not in group for cpu, group in siblings.items()):
        raise ValueError("need Linux CPU topology (thread_siblings_list)")
    if pg_cpu is not None:
        if pg_cpu not in free:
            raise ValueError("PostgreSQL CPU is unavailable")
        free -= siblings[pg_cpu]
    if requested is not None and len(requested) != 4:
        raise ValueError("select four service CPUs")
    cpus = []
    for cpu in requested if requested is not None else sorted(free, key=lambda c: (c not in fast, c)):
        if cpu in free:
            cpus.append(cpu)
            free -= siblings[cpu]
            if len(cpus) == 4:
                break
    if pg_cpu is None and free:
        pg_cpu = min(free)
        free -= siblings[pg_cpu]
    if len(cpus) != 4 or not free:
        raise ValueError("use four distinct service cores and leave separate cores for PostgreSQL and driver")
    return cpus, pg_cpu, free - fast or free


@contextmanager
def primary(home, pg_cpu):
    with tempfile.TemporaryDirectory(prefix="cylor-pg-") as sockets:
        pg = Cluster(Path(sockets))
        pg.data = home / "data"
        pg.account = {"preexec_fn": lambda: os.sched_setaffinity(0, {pg_cpu})}
        try:
            pg.create()
            yield pg
        finally:
            if (pg.data / "postmaster.pid").exists():
                pg.stop()


@contextmanager
def session(pg, directory, mode, cpus, samples, profile, seed=None):
    action = "create" if seed is not None else "serve"
    args = [profile, 1] if seed is not None else []
    s = ref.Process("checkService", "--bench", mode, action, directory, pg.base,
                    pg.conninfo("cylor_signer"), *args, cpus=cpus)

    def record(name, start, cpu=0, **extra):
        # Process CPU includes all the dedicated tasks. Runnable waits
        # can overlap, so keep actual wall time, including contention.
        used = time.clock_gettime_ns(s.clock) - cpu
        wall = time.perf_counter() - start
        samples.append(dict(event=name, wall_ms=round(wall * 1000, 3),
                            cpu_ms=round(used / 1e6, 3), **s.memory(), **extra))

    try:
        if seed is not None:
            s.send(seed)
        key, root, status, ready = [s.reply() for _ in range(4)]
        record(action, s.started)
        assert ready == "listening" and key.startswith("key ")
        s.key = bytes.fromhex(key[4:])
        assert len(s.key) == cylor.sizes(profile)[0] and s.key[4] == profile
        s.root = History(s.key, ref.APP).root
        assert root == line("root", s.root)
        if action == "serve":
            assert status.startswith("stopped")
            start, cpu = time.perf_counter(), time.clock_gettime_ns(s.clock)
            status = ask(pg.base / "control", "recover", *FACTS)
            record("recover", start, cpu)
        assert status.startswith("owner ")
        s.owner = status.split()[1:]
        assert s.owner[:2] == ["1", "1" if action == "serve" else "0"]
        yield s, record
    finally:
        with s.errors, s.proc:
            s.proc.kill()
            os.close(s.queue)
            os.close(s.state)


def installed(pg, root, address, generation, expected_version, cert_bytes):
    """One version per reservation, activation or recovery. Check every level."""
    rows = pg.sql("SELECT level,next_position,encode(certificate,'hex'),generation,version "
                  "FROM cylor.branch JOIN cylor.root USING (root_id) "
                  f"WHERE root_id='\\x{root.hex()}' ORDER BY level").splitlines()
    assert len(rows) == len(address)
    certs = []
    for i, row in enumerate(rows):
        level, pos, cert, gen, version = row.split("|")
        assert (int(level), int(pos), int(gen), int(version)) == (
            i, address[i] + 1, generation, expected_version)
        certs.append(bytes.fromhex(cert))
        assert len(certs[-1]) == (cert_bytes if i else 0)
    return b"".join(certs)


def run_key(pg, home, mode, cpus, profile, seed, index, count, transcript):
    """Key zero signs the entire sweep. The other keys each cross a restart."""
    depth, width, *_ = cylor.decode_profile(profile)
    _, size, descriptor, xmss = cylor.sizes(profile)
    cert_bytes = 68 + descriptor + xmss
    samples, items = [], []
    digest = hashlib.sha512()
    directory = home / str(index)
    certs = b""

    def compare(data):
        digest.update(data)
        if mode == "serial":
            transcript.write(data)
        else:
            assert transcript.read(len(data)) == data, "service byte mismatch"

    def plain(s, record, n):
        nonlocal certs
        address = ref.digits(n, depth, width)
        doc = ref.document(n)
        name = "next" if index and n else ref.event(n, profile)
        if name == "steady" and n == count - 1:
            name = "last"
        start, cpu = time.perf_counter(), time.clock_gettime_ns(s.clock)
        answer = ask(pg.base / "clients", *s.owner, "plain", ref.CONTEXT, doc)
        if name != "steady":
            record(name, start, cpu, ordinal=n)
        assert answer.startswith("signature ")
        sig = bytes.fromhex(answer[10:])
        assert len(sig) == size
        compare(sig)
        if name != "steady":
            generation = int(s.owner[1])
            activations = sum(n // width**k + 1 for k in range(1, depth))
            version = n + 1 + 2 * activations + generation
            active = installed(pg, s.root, address, generation, version, cert_bytes)
            if name == "bottom-rollover":
                assert active != certs and active[:-cert_bytes] == certs[:-cert_bytes]
            elif n:
                assert active == certs
            certs = active
            samples[-1]["certificates_sha512"] = hashlib.sha512(certs).hexdigest()
        assert sig[1:].startswith(certs)
        items.append((ref.CONTEXT, doc, sig, address))

    with session(pg, directory, mode, cpus, samples, profile, seed) as (s, record):
        key = s.key
        compare(key)
        for n in range(count):
            plain(s, record, n)
            if (n + 1) % 512 == 0:
                ref.note(mode, hex(profile), n + 1, "signed")
        if count == width ** depth:
            assert ask(pg.base / "clients", *s.owner, "plain", ref.CONTEXT,
                       ref.document(count)) == "exhausted"
    if index:
        with session(pg, directory, mode, cpus, samples, profile) as (s, record):
            assert s.key == key
            plain(s, record, 1)
    _, usage = ref.offline(s, items)
    assert usage["exit"] == 0
    checked = ref.model_accepts(s, [items[r["ordinal"]] for r in samples if "ordinal" in r])
    return dict(samples=samples, offline_verified=len(items), model_verified=checked,
                exhausted=count == width ** depth, key_and_signatures_sha512=digest.hexdigest())


def measure(out, profile, signatures, keys, cpus, pg_cpu, allowed, drive=None):
    env = out["environment"]
    del env["doubt_limit"]
    env["binary_sha256"] = {name: hashlib.sha256((ref.BIN / name).read_bytes()).hexdigest()
                            for name in EXECUTABLES}
    env["workers"] = "serial on first core, four-way on all four, verifier on first"
    env["timing"] = "unadjusted wall and whole service process CPU, cumulative process VmHWM"
    env["store"].update(kind="service", drive=drive or pgbench.drive(), pg_cpu=pg_cpu)
    seeds = [secrets.token_bytes(64) for _ in range(keys)]
    with tempfile.TemporaryFile() as transcript:
        for mode in ("serial", "parallel"):
            group = out[mode] = {"load_start": os.getloadavg(), "keys": []}
            transcript.seek(0)
            with tempfile.TemporaryDirectory(dir=ref.STORE) as tmp, primary(Path(tmp), pg_cpu) as pg:
                group["postgres"] = pgbench.settings(pg)
                for i, seed in enumerate(seeds):
                    ref.note(hex(profile), mode, "key", i)
                    group["keys"].append(run_key(pg, Path(tmp), mode,
                        cpus if mode == "parallel" else cpus[:1], profile, seed, i,
                        1 if i else signatures, transcript))
            group["load_end"] = os.getloadavg()
        assert not transcript.read(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", help="standard or " + ", ".join(CASES))
    parser.add_argument("--cpus", help="four comma-separated service CPU numbers")
    parser.add_argument("--pg-cpu", type=int)
    parser.add_argument("--out", type=Path, default=DEFAULT / "results")
    parser.add_argument("--store", type=Path, default=DEFAULT / "store")
    parser.add_argument("--drive", help="backing drive description when sysfs cannot identify it")
    args = parser.parse_args()
    names = CASES if args.cases == ["standard"] else args.cases
    if set(names) - CASES.keys():
        parser.error("unknown case")
    allowed = os.sched_getaffinity(0)
    fast = ref.cpu_list("/sys/devices/cpu_core/cpus")
    siblings = {c: ref.cpu_list(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")
                for c in allowed}
    try:
        requested = list(map(int, args.cpus.split(","))) if args.cpus else None
        cpus, pg_cpu, driver = placement(siblings, fast, requested, args.pg_cpu)
    except ValueError as error:
        parser.error(str(error))
    os.sched_setaffinity(0, driver)
    ref.CPU, ref.STORE = cpus[0], args.store.resolve()
    ref.STORE.mkdir(parents=True, exist_ok=True)
    with snapshot():
        for name in names:
            params = dict(**CASES[name], cpus=cpus, pg_cpu=pg_cpu, allowed=sorted(allowed))
            if args.drive:
                params["drive"] = args.drive
            ref.run_case(name, measure, params, args.out)


if __name__ == "__main__":
    main()
