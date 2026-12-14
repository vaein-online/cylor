"""Benchmark cylorService on disposable PostgreSQL 17 primaries (Linux).

    make -C security bench-postgres
    make -C security bench-postgres-sizing
    python3 -B security/model/bench_postgres.py sign-0x11 --cpu 2 --pg-cpu 3

Only the ordinary service creates a key or changes a row. Use a fresh
primary per case, a private socket directory and the same disk for the
database and the signer's files. Timings and checks follow bench_reference.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import tempfile
import time

import bench_reference as ref
from bench_reference import APP, CONTEXT, add, digits, document, event, note
import cylor
from history import History, Record
from test_postgres import BIN, Cluster, FACTS, ask, line

SERVICE = BIN / "cylorService"
DEFAULT = ref.SECURITY / ".build/bench/postgres"
STANDARD = {
    **{f"sign-0x{p:02x}": dict(profile=p, signatures=n, keys=3)
       for p, n in [(1, 1024), (0x11, 3089), (0x22, 6161)]},
    **{f"history-0x{p:02x}": dict(profile=p, records=n, repeat=5)
       for p, n in [(1, 1024), (0x11, 4096), (0x22, 2048)]},
}
# A second batch with the same three bottom rollovers and two restarts.
# Use the 0x22 history length for all three additional defaults.
SIZING = {
    **{f"sign-0x{p:02x}": dict(profile=p, signatures=3 * cylor.decode_profile(p)[1] + 17, keys=3)
       for p in (0x12, 0x21, 0x23)},
    **{f"history-0x{p:02x}": dict(profile=p, records=2048, repeat=5)
       for p in (0x12, 0x21, 0x23)},
}
CASES = STANDARD | SIZING
MODES = ("compact", "archive")
TIMEOUT = 600  # a checkpoint can reauthenticate thousands of signatures


def gaps(n):
    return sorted({g for g in (0, 1, 4, 16, 64, 256, 510, 1022, 2046, n - 2) if g <= n - 2})


def drive():
    """Follow device-mapper slaves and partitions to the physical drive."""
    device = ref.STORE.stat().st_dev
    node = Path(f"/sys/dev/block/{os.major(device)}:{os.minor(device)}")

    def describe(path):
        path = path.resolve()
        if (path / "partition").exists():
            path = path.parent
        if (path / "device/model").exists():
            return (path / "device/model").read_text().strip()
        children = sorted((path / "slaves").glob("*"))
        if not children:
            raise SystemExit("cannot identify backing drive, supply --drive")
        return ", ".join(map(describe, children))

    return describe(node)


def settings(pg):
    values = json.loads(pg.sql("""
        SELECT json_object_agg(name, current_setting(name)) FROM pg_settings
        WHERE name IN ('server_version', 'fsync', 'full_page_writes', 'synchronous_commit',
          'wal_sync_method', 'wal_level', 'wal_compression', 'shared_buffers', 'block_size',
          'autovacuum', 'checkpoint_timeout', 'max_wal_size', 'data_checksums')"""))
    assert values["server_version"].startswith("17.")
    assert all(values[key] == "on" for key in ("fsync", "full_page_writes", "synchronous_commit"))
    return values


def storage(pg):
    """Read between requests. Includes indexes, TOAST and reusable space."""
    return json.loads(pg.sql("""
        SELECT json_build_object(
          'database', pg_database_size(current_database()),
          'relations', (SELECT json_object_agg(relname, pg_total_relation_size(oid))
                        FROM pg_class WHERE relnamespace = 'cylor'::regnamespace
                          AND relkind IN ('r', 'S')),
          'certificates', (SELECT coalesce(sum(length(certificate)), 0) FROM cylor.branch),
          'publications', (SELECT count(*) FROM cylor.publication),
          'retained', (SELECT count(*) FROM cylor.reader_record),
          'wal_position', pg_wal_lsn_diff(pg_current_wal_insert_lsn(), '0/0'))"""))


def memory(pid):
    fields = dict(row.split(":", 1) for row in Path(f"/proc/{pid}/status").read_text().splitlines())
    return {key: int(fields[name].split()[0]) for key, name in
            (("rss_kib", "VmRSS"), ("peak_kib", "VmHWM"))}


class Service(ref.Process):
    """Use the reference driver's process clock but the service's sockets."""

    def __init__(self, pg, directory, mode, *args):
        self.pg = pg
        super().__init__(SERVICE, mode, directory, pg.base, pg.conninfo("cylor_signer"), *args)

    def start(self, out, mode):
        key, root, status, listening = [self.reply() for _ in range(4)]
        add(out, mode, self.since(self.switches, True, self.started, 0, 0, self.own, True))
        assert listening == "listening" and key.startswith("key ")
        self.key = bytes.fromhex(key[4:])
        assert root == line("root", History(self.key, APP).root)
        if mode == "serve":
            assert status.startswith("stopped")
            mark = self.mark()
            status = self.control("recover", *FACTS)
            add(out, "recover", self.since(*mark, True))
        assert status.startswith("owner ")
        self.owner = status.split()[1:]
        self.backend = int(self.pg.sql("SELECT pid FROM pg_stat_activity WHERE usename='cylor_signer'"))
        self.db_clock = (~self.backend << 3) | 2

    def control(self, *words):
        return ask(self.pg.base / "control", *words, timeout=TIMEOUT)

    def client(self, *words):
        return ask(self.pg.base / "clients", *self.owner, *words, timeout=TIMEOUT)

    def timed(self, out, name, *words):
        # Bound possible overlap of the two processes' runnable waits.
        # Charge all driver wait to doubt too: a socket write may block.
        mark = self.mark()
        asleep = ref.asleep(self.db_state)
        cpu, wait = time.clock_gettime_ns(self.db_clock), ref.ready(self.db_queue)
        answer = self.client(*words)
        sleeps = ref.asleep(self.db_state)
        dcpu = (time.clock_gettime_ns(self.db_clock) - cpu) / 1e6
        dwait = (ref.ready(self.db_queue) - wait) / 1e6
        wall, service, queued, doubt = self.since(*mark, True)
        doubt += ref.TICK * ((not asleep) + (not sleeps)) + min(queued, dwait)
        doubt += max(0, service + dcpu + queued + dwait - wall)
        add(out, name, (wall, service, round(queued + dwait, 3), round(doubt, 3)))
        out.setdefault(name + "_backend_cpu_ms", []).append(round(dcpu, 3))
        out.setdefault(name + "_backend_wait_ms", []).append(round(dwait, 3))
        return answer

    def snapshot(self, out, n):
        primary = int((self.pg.data / "postmaster.pid").read_text().splitlines()[0])
        residents = {"primary": memory(primary), "backend": memory(self.backend)}
        rows = self.pg.sql("SELECT backend_type, pid FROM pg_stat_activity "
                           "WHERE backend_type <> 'client backend'")
        for row in rows.splitlines():
            kind, pid = row.split("|")
            try:
                residents[kind] = memory(pid)
            except (FileNotFoundError, ProcessLookupError, KeyError):
                continue  # a short-lived worker ended
        out.setdefault("snapshots", {})[str(n)] = {
            "service": self.memory(), "postgres": residents, "bytes": storage(self.pg)}


@contextmanager
def session(pg, directory, out, mode, *args):
    service = Service(pg, directory, mode, *args)
    try:
        service.start(out, mode)
        with (open(f"/proc/{service.backend}/schedstat", "rb") as queue,
              open(f"/proc/{service.backend}/stat", "rb") as state):
            service.db_queue, service.db_state = queue.fileno(), state.fileno()
            yield service
    finally:
        # Peaks come from the snapshots. Process.close() would try to read
        # /proc again, masking the original error if the service already exited.
        with service.errors, service.proc:
            service.proc.kill()
            os.close(service.queue)
            os.close(service.state)


def sign(pg, home, out, profile, signatures, keys):
    d, b, *_ = cylor.decode_profile(profile)
    run = out["run"] = {}
    checked = verified = 0
    for i in range(keys):
        note(out["case"], "key", i)
        directory = home / str(i)
        items = []

        def plain(s, data, name, o):
            answer = s.timed(data, name, "plain", CONTEXT, document(o))
            assert answer.startswith("signature ")
            sig = bytes.fromhex(answer[10:])
            assert len(sig) == cylor.sizes(profile)[1]
            items.append((CONTEXT, document(o), sig, digits(o, d, b)))

        with session(pg, directory, out, "create", profile, 1) as s:
            key = s.key
            if i == 0:
                s.snapshot(run, 0)
            plain(s, out, "first", 0)
            if i == 0:
                s.snapshot(run, 1)
                for o in range(1, signatures):
                    plain(s, run, "sign", o)
                    if (o + 1) % 512 == 0 or o + 1 == signatures:
                        s.snapshot(run, o + 1)
                        note(out["case"], o + 1, "signed")
                if signatures == b ** d:
                    assert s.timed(run, "exhausted", "plain", CONTEXT, document(signatures)) == "exhausted"
        if i:
            with session(pg, directory, out, "serve") as s:
                assert s.key == key
                plain(s, out, "restart", 1)
                s.snapshot(out, i)
        samples, usage = ref.offline(s, items)
        assert usage["exit"] == 0
        out.setdefault("offline", []).append(samples)
        verified += len(items)
        selected = sorted({*range(0, len(items), max(1, len(items) // 32)), len(items) - 1})
        checked += ref.model_accepts(s, [items[k] for k in selected])
    out["facts"].update(run_signatures=signatures, offline_verified=verified, model_accepted=checked,
                        run_events=[[o, event(o, profile)] for o in range(1, signatures)
                                    if event(o, profile) != "steady"], exhausted=signatures == b ** d)


def reader(s, number, mode):
    answer = s.control("reader", number, APP, mode)
    assert answer.startswith("reader ")
    return number, answer.split()[1], APP, mode


def history(pg, home, out, profile, records, repeat):
    milestones = {1, 128, 256, 512, records, *range(1024, records, 512)}
    docs = [document(k) for k in range(records)]
    packages, skips, commitments = [], [], []
    with session(pg, home / "root", out, "create", profile, 1) as s:
        model = History(s.key, APP)
        s.snapshot(out, 0)
        for k, doc in enumerate(docs):
            answer = s.timed(out, "publish", "publish", APP, k, doc)
            assert answer.startswith("package ")
            packages.append(bytes.fromhex(answer[8:]))
            if k + 1 in milestones:
                s.snapshot(out, k + 1)
                note(out["case"], "published", k + 1)
        assert s.timed(out, "retry", "publish", APP, records - 1, docs[-1]) == line("package", packages[-1])
        v = ref.Process("cylorRef", "offline", s.key)
        try:
            before = model.genesis.commitment
            for k, pkg in enumerate(packages):
                row = s.timed(out, "read", "read", APP, k).split()
                assert row[:2] == ["row", pkg.hex()]
                skip = bytes.fromhex(row[2])
                address = cylor.path(digits(k, model.depth, model.width))
                context = model.context(k, before)
                digest = model.digest(context, docs[k])
                assert skip == address + digest
                after = model.step(address, context, digest)
                answer, timing = v.ask("inspect", APP, docs[k], pkg)
                assert answer == line("verified", k, before, after, k)
                add(out, "inspect", timing)
                skips.append(skip)
                commitments.append(after)
                before = after
            for k in {0, 1, records // 2, records - 1}:
                entry = model.inspect(Record(docs[k], packages[k]))
                assert entry.k == k and entry.skip == skips[k]
            audit(s, out, docs, packages, commitments, milestones)
            assert v.close()["exit"] == 0
        finally:
            v.kill()
    # A new service and backend keep archive reauthentication out of bridge peaks.
    with session(pg, home / "root", out, "serve") as s:
        assert s.key == model.pk
        v = ref.Process("cylorRef", "offline", s.key)
        try:
            bridges(s, out, docs, packages, skips, commitments, model, v, repeat)
            assert v.close()["exit"] == 0
        finally:
            v.kill()
    out["facts"].update(records=records, offline_verified=records,
                        package_bytes=len(packages[0]), skip_bytes=len(skips[0]),
                        kept={"compact": 1, "archive": records})


def audit(s, out, docs, packages, commitments, milestones):
    n = len(docs)
    readers = {}
    for number, mode in enumerate(MODES, 1):
        part = out[mode] = {}
        who = reader(s, number, mode)
        s.snapshot(part, 0)
        for k, (doc, pkg) in enumerate(zip(docs, packages)):
            assert s.timed(part, "receive", "receive", *who, doc, pkg, "-", "f") == "linked"
            if k + 1 in milestones:
                s.snapshot(part, k + 1)
                note(out["case"], mode, k + 1)
        expected = line("checkpoint", n, n, commitments[-1], n, n, "-", "-", 1 if number == 1 else n, 0)
        assert s.client("checkpoint", *who) == expected
        readers[mode] = who, expected
    # Switching readers drops the cached checkpoint. Reopening authenticates
    # every retained record before it reports the same state.
    for mode, (who, expected) in readers.items():
        assert s.timed(out[mode], "reopen", "checkpoint", *who) == expected
        s.snapshot(out[mode], "reopen")


def bridges(s, out, docs, packages, skips, commitments, model, v, repeat):
    out["bridge"] = {}
    first = docs[0], packages[0]
    number = 2
    for gap in gaps(len(docs)):
        part = out["bridge"][str(gap)] = {}
        k = gap + 1
        later = docs[k], packages[k]
        proof = b"".join(skips[1:k])
        part["bridge_bytes"] = len(proof)
        assert model.compare(Record(*first), Record(*later), proof or None) == "agree"
        for attempt in range(repeat):
            number += 1
            who = reader(s, number, "compact")
            assert s.client("receive", *who, *first, "-", "-") == "linked"
            if gap and not attempt:
                assert s.client("receive", *who, *later, "-", "-") == "gap"
                assert s.client("receive", *who, *later, proof, "f") == "incomplete"
            verdict = s.timed(part, "receive", "receive", *who, *later, proof, "-")
            assert verdict == ("bridged" if gap else "linked")
            assert s.client("checkpoint", *who) == line("checkpoint", 2, k + 1, commitments[k],
                k + 1, 1 if gap else 2, "-", f"1:{k}" if gap else "-", 1, 0)
            answer, timing = v.ask("compare", APP, *first, *later, proof)
            assert answer == "agree"
            add(part, "compare", timing)
        s.snapshot(part, gap)


def measure(out, profile, **params):
    env = out["environment"]
    env["binary_sha256"] = {name: hashlib.sha256(path.read_bytes()).hexdigest()
                            for name, path in [("cylorService", SERVICE), ("cylorRef", ref.BIN / "cylorRef")]}
    env["workers"] = "one client, one service, one persistent database session"
    env["socket_timeout_s"] = TIMEOUT
    env["timing"] = {
        "_ms": "start through listening or socket request through reply, including driver and clock reads",
        "_cpu_ms": "cylorService alone, or cylorRef alone for offline checks",
        "_backend_cpu_ms": "additional CPU of the connected PostgreSQL backend on client requests",
        "_wait_ms": "runnable delay of service (or verifier), driver and any measured backend",
        "_backend_wait_ms": "part of wait on the connected backend",
        "_doubt_ms": "nonzero by index, including possible overlap of waits and clocks read awake",
    }
    out["facts"] = {"layout": ref.layout(profile), "application_bytes": len(APP), "document_bytes": 32}
    del out["facts"]["layout"]["signer_store_bytes"]  # the local test image only
    with (tempfile.TemporaryDirectory(dir=ref.STORE) as home,
          tempfile.TemporaryDirectory(prefix="cylor-pg-") as sockets):
        pg = Cluster(Path(sockets))
        pg.data = Path(home) / "data"
        pg.account = {"preexec_fn": lambda: os.sched_setaffinity(0, {PG_CPU})}
        try:
            pg.create()
            env["store"].update(kind="cylorService", drive=DRIVE, postgres=settings(pg), pg_cpu=PG_CPU)
            out["empty_bytes"] = storage(pg)
            action = history if "records" in params else sign
            action(pg, Path(home), out, profile, **params)
        finally:
            if (pg.data / "postmaster.pid").exists():
                pg.stop()


def main():
    global PG_CPU, DRIVE, TIMEOUT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", help="standard, sizing, or " + ", ".join(CASES))
    parser.add_argument("--store", type=Path, default=DEFAULT / "store")
    parser.add_argument("--out", type=Path, default=DEFAULT / "results")
    parser.add_argument("--drive", help="backing drive description when sysfs cannot identify it")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--pg-cpu", type=int)
    parser.add_argument("--timeout", type=int, default=TIMEOUT,
                        help="driver socket timeout in seconds (default %(default)s)")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("use a positive socket timeout in seconds")
    TIMEOUT = args.timeout
    names = args.cases
    if len(names) == 1:
        names = {"standard": STANDARD, "sizing": SIZING}.get(names[0], names)
    if set(names) - CASES.keys():
        parser.error("unknown case")
    allowed = os.sched_getaffinity(0)
    fast = ref.cpu_list("/sys/devices/cpu_core/cpus") & allowed
    chosen = {args.cpu, args.pg_cpu} - {None}
    if len(allowed) < 3 or not chosen <= allowed or args.cpu is not None and args.cpu == args.pg_cpu:
        parser.error("use distinct allowed service and database CPUs and leave one for the driver")
    available = sorted(allowed - chosen, key=lambda c: (c in fast, c))
    ref.CPU = args.cpu if args.cpu is not None else available.pop()
    PG_CPU = args.pg_cpu if args.pg_cpu is not None else available.pop()
    os.sched_setaffinity(0, set(available) - fast or available)
    ref.STORE = args.store.resolve()
    ref.STORE.mkdir(parents=True, exist_ok=True)
    DRIVE = args.drive or drive()
    for name in names:
        ref.run_case(name, measure, CASES[name], args.out)


if __name__ == "__main__":
    main()
