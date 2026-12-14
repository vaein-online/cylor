"""Replay the pause-producing parts of the sign and far cases in eight modes.

The same disposable fixture is signed in isolated stores, always with
the same inputs. The transcript digest includes every signature, including
the fill between boundaries. Wall time is not adjusted for scheduling.
"""
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import tempfile
import time

import bench_reference as b
import cylor

MODES = ["+".join(flags) or "serial" for flags in
         itertools.chain.from_iterable(itertools.combinations(("parallel", "ahead", "disk"), n)
                                       for n in range(4))]
PROFILES = [params["profile"] for name, (_, params, _) in b.CASES.items()
            if name.startswith("sign-")] + [0x20]
UPPER = [(p, k) for p in PROFILES if p != 0x20 for k in range(2, cylor.decode_profile(p)[0])]
DEFAULT = b.SECURITY / ".build/bench/pauses"


class Publisher(b.Root):
    def __init__(self, profile, mode, cpus, seed, test=False):
        super().__init__(profile, seed)
        self.mode = mode
        self.cpus = cpus
        self.cache = self.home / "publisher.cache"
        self.test = test

    def start(self, create=False):
        action = "create" if create else "open"
        args = [self.path, self.profile if create else self.key]
        parallel = "parallel" in self.mode
        if self.test or "disk" in self.mode or "ahead" in self.mode:
            command = ["benchPauses", 4 if parallel else 1, "disk" if "disk" in self.mode else "ram", action]
        else:
            command = ["cylorRef"] + (["--parallel"] if parallel else []) + [action, "publisher"]
        self.session = proc = b.Process(*command, *args, cpus=self.cpus)
        proc.send(self.seed)
        line, timing = proc.greeting()
        assert line.startswith("key "), line[:80]
        if create:
            self.key = bytes.fromhex(line[4:])
            assert len(self.key) == cylor.sizes(self.profile)[0]
        assert line == "key " + self.key.hex()
        return timing


def cache_bytes(directory):
    """A failed or interrupted replacement may leave an unusable writing file."""
    return sum(f.stat().st_size for f in directory.glob("nodes-*"))


def run(root, upper=0):
    d, w = root.depth, root.width
    out, facts, items = {}, {}, []
    transcript = hashlib.sha512()
    calls = 0

    def sample(name, timing):
        out[name] = {"wall_ms": timing[0], "cpu_ms": timing[1], **root.session.memory(),
                     "store_bytes": root.size(),
                     "cache_bytes": cache_bytes(root.cache)}
        if upper and "parallel" not in root.mode:
            # since() models a single runnable thread. Its doubt metric
            # would count useful CPU overlap as error for several workers.
            out[name].update(wait_ms=timing[2], doubt_ms=timing[3])

    def state():
        return root.session.ask("state")[0]

    def sign(i, name=None):
        nonlocal calls
        doc = b.document(i)
        sig, timing = root.plain(doc)
        assert isinstance(sig, bytes) and len(sig) == cylor.sizes(root.profile)[1]
        transcript.update(sig)
        calls += 1 + sum(i % w ** k == 0 for k in range(1, d))
        if name:
            sample(name, timing)
            address = b.digits(i, d, w)
            items.append((b.CONTEXT, doc, sig, address))
            active, counter, certs, _, _ = b.frontier(root)
            assert (active, counter) == (address[:-1], address[-1] + 1)
            assert sig[1:].startswith(b"".join(certs))
            assert root.state()["signing_calls"] == calls
            facts[name] = {"ordinal": i, "calls_in_process": calls,
                           "certificates_sha512": hashlib.sha512(b"".join(certs)).hexdigest()}

    def cross(start, name):
        if "ahead" in root.mode:
            before = state(), (root.path / "current").read_bytes()
            answer, timing = root.session.ask("prepare")
            sample("prepare_" + name, timing)
            target = "/".join(map(str, b.digits(start + w, d, w)))
            assert answer.startswith(f"prepared {target} "), answer
            assert before == (state(), (root.path / "current").read_bytes())
        for i in range(start + 1, start + w):
            sign(i, name + "_last" if i == start + w - 1 else None)
        sign(start + w, name)

    sample("create", root.start(True))
    transcript.update(root.key)
    root.close()
    root.start()
    sign(0, "first")
    if not upper and d > 1:
        cross(0, "bottom")
    root.close()
    if not upper:
        calls = 0
        root.start()
        sign((w if d > 1 else 0) + 1, "restart")
        root.close()
    if upper or root.profile == 0x20:
        # Same jumps and restarts as bench_reference.far. The last
        # process signs a full bottom slot and crosses w**k.
        k = upper or 2
        for level in range(d - k, d - 1):
            step = b.jump(root, level, w - 1)
            if upper:
                facts.setdefault("jumps", []).append(step)
            else:
                facts["jump"] = step
            calls = 0
            root.start()
            start = w ** k - w ** (d - 1 - level)
            final = level == d - 2
            sign(start, "restart_rollover" if final else f"level_{level}")
            if not final:
                root.close()
        cross(start, "upper")
        root.close()
    b.offline(root, items)
    facts["model_verified"] = b.model_accepts(root, items)
    facts["transcript_sha512"] = transcript.hexdigest()
    return {"samples": out, "facts": facts}


def cases(profiles, far):
    if far:
        return [(p, k, f"far-0x{p:02x}-{k}") for p, k in UPPER if p in profiles]
    return [(p, 0, f"0x{p:02x}") for p in sorted(profiles)]


def collect(directory, far=False):
    """Pack the raw samples once per run, sharing only identical machine fields."""
    shared, runs = None, []
    expected = {}
    for profile, _, name in cases(PROFILES, far):
        for mode in MODES:
            path = directory / f"{name}-{mode}.json"
            record = json.loads(path.read_text())
            env = record.pop("environment")
            assert (record["profile"], record["mode"]) == (profile, mode), path
            for key in ("date", "load_average", "workers", "pinned_cpu"):
                record[key] = env.pop(key)
            if env["uncommitted"] or (shared is not None and env != shared):
                raise SystemExit(f"expected one clean build and machine: {path}")
            if expected.setdefault(name, record["facts"]) != record["facts"]:
                raise SystemExit(f"replay differs: {path}")
            shared = env
            runs.append(record)
    path = directory / ("upper.json" if far else "pauses.json")
    path.write_text('{"environment": ' + b.compact_json(shared) + ',\n "runs": [\n' +
                    ",\n".join(json.dumps(r) for r in runs) + '\n ]}\n')
    b.note("wrote", path)


@contextmanager
def snapshot(directory, executables=("cylorRef", "benchPauses")):
    """All restarts and the offline verifier use the same binaries."""
    original = b.BIN
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        copied = Path(tmp)
        for exe in executables:
            shutil.copy2(original / exe, copied / exe)
        b.BIN = copied
        try:
            yield
        finally:
            b.BIN = original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modes", nargs="+", help="collect, all or names from " + ", ".join(MODES))
    parser.add_argument("--cpus", help="comma-separated CPU numbers, first used for serial builds")
    parser.add_argument("--far", action="store_true", help="the standard far-* upper rollovers")
    parser.add_argument("--profiles", nargs="+", type=lambda x: int(x, 0), default=PROFILES)
    parser.add_argument("--out", type=Path, default=DEFAULT)
    args = parser.parse_args()
    if args.modes == ["collect"]:
        return collect(args.out, args.far)
    modes = MODES if args.modes == ["all"] else args.modes
    cpus = list(map(int, args.cpus.split(","))) if args.cpus else sorted(os.sched_getaffinity(0))
    if len(set(cpus)) != len(cpus) or not set(cpus) <= os.sched_getaffinity(0):
        parser.error("choose distinct CPUs from the allowed set")
    if len(cpus) < 4 and any("parallel" in m for m in modes):
        b.note("fewer than four CPUs available for four jobs")
    b.CPU = cpus[0]
    b.STORE = DEFAULT / "stores"
    b.STORE.mkdir(parents=True, exist_ok=True)
    args.out.mkdir(parents=True, exist_ok=True)
    with snapshot(b.STORE):
        measure(args, modes, cpus)


def measure(args, modes, cpus):
    env = b.environment()
    env["binary_sha256"] = {exe: hashlib.sha256((b.BIN / exe).read_bytes()).hexdigest()
                            for exe in ("cylorRef", "benchPauses")}
    env["timing"] = {"wall_ms": "request to whole reply, including scheduling and local store",
                     "cpu_ms": "process CPU including workers", "peak_kib": "process VmHWM so far"}
    del env["doubt_limit"]
    if args.far:
        env["timing"].update(wait_ms="serial only, time ready to run off CPU",
                             doubt_ms="serial only, uncertainty from bench_reference.Process.since")
    for mode in modes:
        assert mode in MODES
        affinity = cpus[:4 if "parallel" in mode else 1]
        for profile, k, name in cases(args.profiles, args.far):
            if profile not in PROFILES and (profile, mode) != (0x07, "parallel"):
                raise SystemExit("use a height-10 benchmark profile or parallel --profiles 0x07")
            case = f"{name}-{mode}"
            env.update(workers=4 if "parallel" in mode else 1, pinned_cpu=affinity,
                       date=datetime.now(timezone.utc).isoformat(timespec="seconds"),
                       load_average=Path("/proc/loadavg").read_text().strip())
            b.note(case, "start")
            start = time.monotonic()
            label = name if k else profile
            seed = hashlib.sha512(f"disposable pause comparison {label}".encode()).digest()
            with Publisher(profile, mode, set(affinity), seed) as root:
                record = run(root, k)
            if k:
                record["levels"] = k
            record.update(mode=mode, profile=profile, environment=env, seconds=round(time.monotonic() - start, 2))
            (args.out / (case + ".json")).write_text(b.compact_json(record) + "\n")
            b.note(case, record["seconds"], "s")


if __name__ == "__main__":
    main()
