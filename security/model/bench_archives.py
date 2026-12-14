"""Compare a historical archive baseline with the current checkout on PostgreSQL 17."""
import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

import bench_audit
import bench_postgres as pgbench
from bench_postgres_trees import primary
import bench_reference as ref
from history import History, Record
from test_postgres import line

BASE = "835951a43c23798461a3a2219d7d96a198fd5f69"
PACKED_BASE = "d3df04d4cc0036108f5e88f7841bba08f9d3062c"
AUDIT_BASE = "f946e2e6a3038192609a93f7cef16521caccf9ac"
DEFAULT = pgbench.DEFAULT / "archives"
CASES = {name: dict(profile=p["profile"], records=p["records"])
         for name, p in pgbench.STANDARD.items() if name.startswith("history-")}
# Exercise a full batch of maximum-size documents and one more row.
CASES["large-0x01"] = dict(profile=1, records=17, document_bytes=1 << 20)
BUILDS = ("baseline", "packed")
REPEATS = 3


def build_snapshot(tmp, revision, probe, baseline):
    """Build a pinned tree without touching the working checkout."""
    tmp.mkdir()
    if revision in (BASE, PACKED_BASE, AUDIT_BASE):
        archive = ref.SECURITY / "baselines" / (revision[:7] + ".tar.gz")
        subprocess.run(["tar", "-xzf", archive], check=True, cwd=tmp)
    else:
        data = subprocess.check_output(["git", "archive", revision, "lean"], cwd=ref.SECURITY)
        subprocess.run(["tar", "-xf", "-"], input=data, check=True, cwd=tmp)
    pg = tmp / "lean/postgres"
    if probe:
        shutil.copyfile(ref.SECURITY / "lean/postgres/MemoryProbe.lean", pg / "MemoryProbe.lean")
        with (pg / "lakefile.lean").open("a") as lake:
            lake.write("\nlean_lib MemoryProbe\n")
        if baseline == AUDIT_BASE:
            bench_audit.instrument(pg, revision == AUDIT_BASE)
        else:
            shutil.copyfile(ref.SECURITY / "lean/postgres/ArchiveProbe.lean", pg / "Service.lean")
    subprocess.run(["lake", "build", "cylorService"], check=True, cwd=pg)
    return pg / ".lake/build/bin/cylorService"


@contextmanager
def binaries(baseline, probe):
    """Keep the two executables and offline verifier fixed through every restart."""
    original, service = ref.BIN, pgbench.SERVICE
    with tempfile.TemporaryDirectory(dir=ref.STORE) as tmp:
        ref.BIN = Path(tmp)
        try:
            old = build_snapshot(ref.BIN / "old", baseline, probe, baseline)
            new = build_snapshot(ref.BIN / "new", "HEAD", True, baseline) if probe else service
            for name, source in [("baseline", old), ("packed", new),
                                 ("cylorRef", original / "cylorRef")]:
                shutil.copy2(source, ref.BIN / name)
            yield
        finally:
            ref.BIN, pgbench.SERVICE = original, service


def memory(s):
    return {"service": s.memory(), "backend": pgbench.memory(s.backend)}


def publish(s, profile, n, document_bytes):
    """One publisher. Inspect every package offline before using it in both arms."""
    model = History(s.key, ref.APP)
    before = model.genesis.commitment
    size = ref.layout(profile)["signature_bytes"] + 112
    items = []
    digest = hashlib.sha256()
    v = ref.Process("cylorRef", "offline", s.key)
    try:
        for i in range(n):
            doc = ref.document(i, document_bytes)
            answer = s.client("publish", ref.APP, i, doc)
            assert answer.startswith("package ")
            package = bytes.fromhex(answer[8:])
            assert len(package) == size
            reply, _ = v.ask("inspect", ref.APP, doc, package)
            fields = reply.split()
            assert fields[:3] == ["verified", str(i), before.hex()] and fields[4:] == [str(i)]
            before = bytes.fromhex(fields[3])
            if i in (0, n // 2, n - 1):
                assert model.inspect(Record(doc, package)).after.commitment == before
            digest.update(doc)
            digest.update(package)
            items.append((doc, package))
            if (i + 1) % 512 == 0:
                ref.note(hex(profile), "published and verified", i + 1)
        assert v.close()["exit"] == 0
    finally:
        v.kill()
    return items, before, digest.hexdigest()


def audit(s, number, mode, items, commitment, trace=None):
    who = pgbench.reader(s, number, mode)
    for i, (doc, pkg) in enumerate(items, 1):
        assert s.client("receive", *who, doc, pkg, "-", "f") == "linked"
        if trace is not None:
            trace(s)
        if i % 512 == 0:
            ref.note(mode, number, "audited", i)
    n = len(items)
    expected = line("checkpoint", n, n, commitment, n, n, "-", "-", n if mode == "archive" else 1, 0)
    assert s.client("checkpoint", *who) == expected
    return who, expected


def switch(s, request):
    who, expected = request
    sample = {"before": memory(s)}
    assert s.timed(sample, "switch", "checkpoint", *who) == expected
    sample["after"] = memory(s)
    return sample


def compare(pg, home, out, profile, records, document_bytes):
    root = home / "root"
    pgbench.SERVICE = ref.BIN / "baseline"
    with pgbench.session(pg, root, out, "create", profile, 1) as s:
        key = s.key
        items, commitment, digest = publish(s, profile, records, document_bytes)
        compact = audit(s, 1, "compact", items, commitment)
        out["facts"] = dict(verified=records, document_bytes=len(items[0][0]),
                            package_bytes=len(items[0][1]), transcript_sha256=digest,
                            commitment=commitment.hex())

    # Separate archive IDs with identical inputs. Restart to exclude the
    # publisher from both peaks. Only one service owns the root at a time.
    readers = {}
    for number, build in enumerate(BUILDS, 2):
        pgbench.SERVICE = ref.BIN / build
        arm = out[build] = {"runs": []}
        with pgbench.session(pg, root, arm, "serve") as s:
            assert s.key == key
            arm["start"] = memory(s)
            started = time.perf_counter()
            cpu = time.clock_gettime_ns(s.clock)
            backend = time.clock_gettime_ns(s.db_clock)
            readers[build] = audit(s, number, "archive", items, commitment)
            arm["audit_s"] = dict(wall=round(time.perf_counter() - started, 3),
                                  service=round((time.clock_gettime_ns(s.clock) - cpu) / 1e9, 3),
                                  backend=round((time.clock_gettime_ns(s.db_clock) - backend) / 1e9, 3))
            arm["audited"] = memory(s)
    assert readers["baseline"][1] == readers["packed"][1]
    counts = pgbench.storage(pg)
    assert counts["retained"] == records * 2 + 1 and counts["publications"] == records

    # Each pair opens exactly the same stored archive, even across builds.
    # A new service and backend start with no audit high-water mark.
    for i in range(REPEATS):
        archive = readers[BUILDS[i % 2]]
        for build in BUILDS[::1 if i % 2 == 0 else -1]:
            ref.note(hex(profile), "switch pair", i, build)
            pgbench.SERVICE = ref.BIN / build
            run = {"reader": archive[0][0], "load": os.getloadavg()}
            with pgbench.session(pg, root, run, "serve") as s:
                assert s.key == key
                assert s.client("checkpoint", *compact[0]) == compact[1]
                run["to_archive"] = switch(s, archive)
                run["to_compact"] = switch(s, compact)
            out[build]["runs"].append(run)


def phases(pg, home, out, profile, records, document_bytes):
    """Untimed fresh processes. Read only short memory samples from stdout."""
    root = home / "root"
    pgbench.SERVICE = ref.BIN / "baseline"
    with pgbench.session(pg, root, out, "create", profile, 1) as s:
        key = s.key
        items, commitment, digest = publish(s, profile, records, document_bytes)
        who, expected = audit(s, 2, "archive", items, commitment)
        payload = sum(len(d) + len(p) for d, p in items)
        out["facts"] = dict(verified=records, document_bytes=document_bytes,
                            packed_bytes=payload, charge=payload + 160 * records,
                            transcript_sha256=digest, commitment=commitment.hex())
    for name in (*BUILDS, "split"):
        pgbench.SERVICE = ref.BIN / ("baseline" if name == "split" else name)
        arm = out[name] = {"samples": []}
        with pgbench.session(pg, root, arm, "serve") as s:
            assert s.key == key
            if name == "split":
                assert s.control("split") == "armed"
            assert s.client("checkpoint", *who) == expected
            assert s.control("finish") == "done"
            while True:
                phase, n, rss, peak = s.reply().split()
                arm["samples"].append(dict(phase=phase, n=int(n), rss_kib=int(rss), peak_kib=int(peak)))
                if phase == "verified":
                    break
            assert sum(x["n"] for x in arm["samples"] if x["phase"] == "decoded") == records


def audit_phases(pg, home, out, profile, records, document_bytes):
    """Fresh services read identical signed requests. Exclude the publisher."""
    root = home / "root"
    pgbench.SERVICE = ref.BIN / "baseline"
    with pgbench.session(pg, root, out, "create", profile, 1) as s:
        key = s.key
        items, commitment, digest = publish(s, profile, records, document_bytes)
        payload = sum(len(d) + len(p) for d, p in items)
        out["facts"] = dict(verified=records, document_bytes=document_bytes,
                            packed_bytes=payload, charge=payload + 160 * records,
                            transcript_sha256=digest, commitment=commitment.hex())
    for number, build in enumerate(BUILDS, 2):
        pgbench.SERVICE = ref.BIN / build
        arm = out[build] = {"receives": []}
        with pgbench.session(pg, root, arm, "serve") as s:
            assert s.key == key
            arm["start"] = memory(s)
            def trace(service):
                stages = bench_audit.samples(service, build == "baseline")
                arm["receives"].append(dict(stages=stages, after=memory(service)))

            audit(s, number, "archive", items, commitment, trace)
            arm["audited"] = memory(s)


def measure(out, profile, records, pg_cpu, baseline, probe, drive=None, document_bytes=32):
    env = out["environment"]
    env["baseline"] = baseline
    env["binary_sha256"] = {name: hashlib.sha256((ref.BIN / name).read_bytes()).hexdigest()
                            for name in (*BUILDS, "cylorRef")}
    assert env["binary_sha256"]["baseline"] != env["binary_sha256"]["packed"]
    env["workers"] = "one client, one service, one persistent database session"
    env["timing"] = "bench_postgres.Service.timed, wall and CPU in ms, backend wait included in wait"
    env["payload"] = {"application_bytes": len(ref.APP), "document_bytes": document_bytes}
    with tempfile.TemporaryDirectory(dir=ref.STORE) as tmp, primary(Path(tmp), pg_cpu) as pg:
        env["store"].update(kind="cylorService", drive=drive or pgbench.drive(),
                            postgres=pgbench.settings(pg), pg_cpu=pg_cpu)
        if probe and baseline == AUDIT_BASE:
            env["timing"] = "untimed, reset service VmHWM per stage, cumulative backend VmHWM in KiB"
            audit_phases(pg, Path(tmp), out, profile, records, document_bytes)
        elif probe:
            env["timing"] = "untimed, service VmRSS and reset VmHWM in KiB via ArchiveProbe"
            phases(pg, Path(tmp), out, profile, records, document_bytes)
        else:
            compare(pg, Path(tmp), out, profile, records, document_bytes)


def output_dir(baseline, requested):
    """Each baseline produces identically named files."""
    if requested is not None:
        return requested
    return {BASE: DEFAULT / "results", PACKED_BASE: pgbench.DEFAULT / "loads",
            AUDIT_BASE: pgbench.DEFAULT / "audits"}[baseline]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", help="standard or " + ", ".join(CASES))
    parser.add_argument("--store", type=Path, default=DEFAULT / "store")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--drive")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--pg-cpu", type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--from-packed", dest="baseline", action="store_const", const=PACKED_BASE,
                       help="compare with the packed service")
    group.add_argument("--from-78", dest="baseline", action="store_const", const=AUDIT_BASE,
                       help="compare with the bounded loader")
    parser.set_defaults(baseline=BASE)
    parser.add_argument("--phases", action="store_true",
                        help="probe large-0x01 reopen against packed or audit against bounded")
    args = parser.parse_args()
    baseline = args.baseline
    out = output_dir(baseline, args.out)
    names = CASES if args.cases == ["standard"] else args.cases
    if set(names) - CASES.keys():
        parser.error("unknown case")
    if args.phases and (names != ["large-0x01"] or baseline == BASE):
        parser.error("use --phases with --from-packed or --from-78 and only large-0x01")
    allowed = os.sched_getaffinity(0)
    fast = ref.cpu_list("/sys/devices/cpu_core/cpus")
    selected = {args.cpu, args.pg_cpu} - {None}
    if not selected <= allowed or len(allowed) < 3:
        parser.error("need three allowed CPUs")
    available = allowed.copy()
    for cpu in selected:
        available -= ref.cpu_list(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
    cpus = []
    for requested in (args.cpu, args.pg_cpu):
        if requested is None and not available:
            parser.error("insufficient cores")
        cpu = requested if requested is not None else min(available, key=lambda c: (c not in fast, c))
        group = ref.cpu_list(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
        if cpu not in group or group.intersection(cpus):
            parser.error("select distinct physical cores")
        available -= group
        cpus.append(cpu)
    if not available:
        parser.error("leave a core for the driver")
    ref.CPU, ref.STORE = cpus[0], args.store.resolve()
    ref.STORE.mkdir(parents=True, exist_ok=True)
    with binaries(baseline, args.phases):
        os.sched_setaffinity(0, available - fast or available)
        for name in names:
            params = dict(**CASES[name], pg_cpu=cpus[1], drive=args.drive,
                          baseline=baseline, probe=args.phases)
            ref.run_case("phases" if args.phases else name, measure, params, out)


if __name__ == "__main__":
    main()
