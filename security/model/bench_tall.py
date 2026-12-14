"""Opt-in matched one- and four-core runs on the two single tall trees."""
import argparse
from datetime import datetime, timezone
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
from types import SimpleNamespace

import bench_reference as b
from bench_pauses import Publisher, snapshot
import cylor

PROFILES = (0x07, 0x0b)
WORKERS = {"serial": 1, "parallel": 4}
DEFAULT = b.SECURITY / ".build/bench/tall"


def seed(profile):
    # Public test material. Both stores sign only the same two messages.
    return hashlib.sha512(f"disposable tall comparison {profile}".encode()).digest()


def load():
    return Path("/proc/loadavg").read_text().strip()


def verify(key, samples, *, lean=True):
    """Verify both complete replies without a store, a seed or a tree build."""
    items = [(b.CONTEXT, b.document(i), bytes.fromhex(samples[event]["signature"]), (i,))
             for i, event in enumerate(("first", "restart"))]
    public = SimpleNamespace(key=key)
    if lean:
        _, usage = b.offline(public, items)
        assert usage["exit"] == 0
    assert b.model_accepts(public, items) == 2


def compare(serial, parallel):
    for key in ("seed", "key"):
        assert bytes.fromhex(serial[key]) == bytes.fromhex(parallel[key]), key
    for event in ("first", "restart"):
        left, right = (bytes.fromhex(run["samples"][event]["signature"]) for run in (serial, parallel))
        assert left == right, event


def measure(root, name):
    """One new process per event. Only creation includes process startup."""
    if name != "create":
        root.start()
    sample = {"date": datetime.now(timezone.utc).isoformat(timespec="seconds"),
              "load_average": load()}
    b.note(f"0x{root.profile:02x}", root.mode, name, "start")
    if name == "create":
        timing = root.start(create=True)
    else:
        i = 0 if name == "first" else 1
        signature, timing = root.plain(b.document(i))
        assert len(signature) == cylor.sizes(root.profile)[1]
        sample.update(address=[i], signature=signature.hex())
    sample.update(wall_ms=timing[0], cpu_ms=timing[1], **root.session.memory(),
                  store_bytes=root.size(), load_average_end=load())
    assert os.sched_getaffinity(root.session.proc.pid) == root.cpus
    assert b.frontier(root)[:2] == ((), {"create": 0, "first": 1, "restart": 2}[name])
    assert root.state()["signing_calls"] == int(name != "create")
    root.close()
    b.note(f"0x{root.profile:02x}", root.mode, name, "wall ms", timing[0],
           "CPU ms", timing[1], "peak KiB", sample["peak_kib"])
    return sample


def run(directory, modes, cpus):
    b.CPU = cpus[0]
    b.STORE = directory / "stores"
    b.STORE.mkdir(parents=True, exist_ok=True)
    with snapshot(b.STORE, ("cylorRef",)):
        env = b.environment()
        del env["doubt_limit"]
        if env["uncommitted"] or not env["commit"]:
            raise SystemExit("commit the Lean and model sources before measuring")
        env["timing"] = {"wall_ms": "process start to key or plain request to signature, including store and scheduling",
                         "cpu_ms": "process CPU in the same interval, including workers",
                         "peak_kib": "process VmHWM through the reply"}
        for profile in PROFILES:
            pair = {}
            for mode in modes:
                affinity = cpus[:WORKERS[mode]]
                with Publisher(profile, mode, set(affinity), seed(profile)) as root:
                    samples = {name: measure(root, name) for name in ("create", "first", "restart")}
                    verify(root.key, samples)
                    record = {"profile": profile, "mode": mode, "seed": root.seed.hex(),
                              "key": root.key.hex(), "samples": samples,
                              "environment": dict(env, workers=len(affinity), pinned_cpu=affinity)}
                    path = directory / f"0x{profile:02x}-{mode}.json"
                    path.write_text(b.compact_json(record) + "\n")
                    b.note("verified and wrote", path)
                    pair[mode] = record
            if len(pair) == 2:
                compare(**pair)


def read(directory):
    return {profile: {mode: json.loads((directory / f"0x{profile:02x}-{mode}.json").read_text())
                      for mode in WORKERS} for profile in PROFILES}


def check_run(record, profile, mode, lean):
    env, samples = record["environment"], record["samples"]
    assert (record["profile"], record["mode"]) == (profile, mode)
    assert env["uncommitted"] is False and re.fullmatch("[0-9a-f]{40}", env["commit"])
    assert re.fullmatch("[0-9a-f]{64}", env["binary_sha256"]["cylorRef"])
    assert all(env[k] for k in ("build", "cpu", "machine", "os", "kernel", "lean", "openssl", "memory_kib"))
    assert env["store"]["kind"] and env["store"]["mount"]
    cpus = env["pinned_cpu"]
    assert WORKERS[mode] == env["workers"] == len(cpus) == len(set(cpus))
    # Linux CPU IDs can be sparse. Python's CPU count can also be overridden.
    allowed = set(map(int, env["driver_cpus"].split(",")))
    assert all(type(cpu) is int and cpu >= 0 and cpu in allowed for cpu in cpus)
    assert env["payload"] == {"context_bytes": len(b.CONTEXT), "document_bytes": len(b.document(0))}

    # Bind the public test seed to the instance in the key without deriving a whole tree.
    assert bytes.fromhex(record["seed"]) == seed(profile)
    key = bytes.fromhex(record["key"])
    cfg = cylor.U32(3) + cylor.U8(profile)
    prk = hmac.digest(cylor.MARK, seed(profile), "sha512")
    instance = hmac.digest(prk, cylor.F(b"instance", cfg, b"", b"") + b"\x01", "sha512")
    assert key.startswith(cfg + instance)
    assert set(samples) == {"create", "first", "restart"}
    for event, sample in samples.items():
        assert datetime.fromisoformat(sample["date"]).tzinfo
        for field in ("load_average", "load_average_end"):
            assert re.fullmatch(r"(?:[0-9]+\.[0-9]+ ){3}[0-9]+/[0-9]+ [0-9]+", sample[field])
        wall, cpu = sample["wall_ms"], sample["cpu_ms"]
        assert math.isfinite(wall) and wall > 0 and 0 < cpu <= wall * len(cpus) + b.TICK
        assert type(sample["peak_kib"]) is int and sample["peak_kib"] >= sample["rss_kib"] > 0
        assert sample["store_bytes"] == b.layout(profile)["signer_store_bytes"]
        if event != "create":
            assert sample["address"] == [0 if event == "first" else 1]
    verify(key, samples, lean=lean)
    return {"pinned_cpu": cpus, **{event: {k: sample[k] for k in ("wall_ms", "cpu_ms", "peak_kib")}
                                  for event, sample in samples.items()}}


def check(records, *, lean=False):
    """Check a complete matched set. The standalone report needs only Python."""
    common, profiles = None, {}
    assert set(records) == set(PROFILES)
    for profile, pair in records.items():
        assert set(pair) == set(WORKERS)
        compare(**pair)
        rows = profiles[f"0x{profile:02x}"] = {}
        for mode, record in pair.items():
            rows[mode] = check_run(record, profile, mode, lean)
            machine = {k: v for k, v in record["environment"].items()
                       if k not in ("date", "load_average", "workers", "pinned_cpu", "driver_cpus")}
            assert common is None or common == machine, "different tall tree builds, machines or stores"
            common = machine
    return {"source": "measured", "commit": common["commit"], "cpu": common["cpu"],
            "store": common["store"]["mount"], "profiles": profiles}


def check_cpus(cpus, workers, allowed):
    """Reject unavailable CPUs and SMT siblings before starting a long run."""
    if len(cpus) != workers or len(set(cpus)) != workers or not set(cpus) <= allowed:
        raise ValueError("choose one distinct available CPU per worker")
    if workers > 1:
        for cpu in cpus:
            siblings = b.cpu_list(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
            if siblings.intersection(cpus) != {cpu}:
                raise ValueError("choose four physical cores with distinct Linux thread_siblings_list groups")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", type=Path, metavar="DIR", help="replay stored evidence in Lean and Python")
    action.add_argument("--cpus", help="comma-separated CPU numbers, first used for serial")
    parser.add_argument("--mode", choices=WORKERS, help="default: run both modes in turn")
    parser.add_argument("--out", type=Path, default=DEFAULT)
    args = parser.parse_args()
    if args.check:
        b.CPU = min(os.sched_getaffinity(0))
        check(read(args.check), lean=True)
        print("Tall trees: both key pairs and all eight signatures match. Lean and Python verified addresses 0 and 1.")
        return
    modes = [args.mode] if args.mode else list(WORKERS)
    try:
        cpus = list(map(int, args.cpus.split(",")))
        check_cpus(cpus, max(WORKERS[m] for m in modes), os.sched_getaffinity(0))
    except ValueError as error:
        parser.error(str(error))
    run(args.out, modes, cpus)


if __name__ == "__main__":
    main()
