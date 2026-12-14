"""Benchmark the native Lean reference with disposable keys.

    make -C security bench-quick                              # two minutes, checks the recorded facts
    python3 -B security/model/bench_reference.py list         # every case and its size
    python3 -B security/model/bench_reference.py run sign-0x22
    python3 -B security/model/bench_report.py                 # summary and tables from security/bench

Every signature comes from `cylorRef` through its allocator and its local
store. A case that needs a far position edits the store of its own
disposable key between two processes, forward only: see `jump`.
"""
import argparse
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import resource
import secrets
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import cylor
from bench_tables import DATA, SECURITY
from history import History, Record

if not __debug__:
    raise SystemExit("run without -O: the checks here are assertions, and some of them send requests")

BIN = SECURITY / "lean/crypto/.lake/build/bin"
CONTEXT = b"bench"
APP = b"bench-history"
PUBLIC_SEED = bytes(range(64))
PUBLISHED = {"context": b"example", "document": cylor.U32(0), "root": (
    "cd9ceb68e2a839f9cca3ec35cf6e53bcef0ccc9d59322c782f7c799091ab74fd"
    "858a7239bff12ec1d77da488c98f73f9548dc508b8e8ce40a1c1fe140e1764a4"), "signature_sha512": (
    "3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011a"
    "fd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999")}

CPU = None      # the one CPU every measured process is pinned to
STORE = None    # directory that holds the disposable stores


def note(*words):
    print(datetime.now().strftime("%H:%M:%S"), *words, file=sys.stderr, flush=True)


def token(value):
    if isinstance(value, bytes):
        return value.hex() or "-"
    return str(value)


def document(ordinal, size=32):
    return (ordinal.to_bytes(8, "big") * (size // 8 + 1))[:size]


def digits(ordinal, depth, width):
    return tuple(ordinal // width ** (depth - 1 - k) % width for k in range(depth))


def event(ordinal, profile):
    """What the signer has to do first at this ordinal of a gapless run."""
    d, b, h, s, g = cylor.decode_profile(profile)
    if ordinal == 0:
        return "first"
    zeros = next(k for k in range(d + 1) if k == d or ordinal // b ** k % b)
    if zeros == 1:
        return "bottom-rollover"
    if zeros > 1:
        return "upper-rollover"
    return "block-switch" if ordinal % b % s == 0 else "steady"


class Stopped(RuntimeError):
    pass


# Every timing is three numbers in milliseconds: from the request to the
# whole reply, the program on a processor, and the program or the driver
# ready to run with no processor. The third is what other work on the
# machine cost. The rest of the first is time blocked: the store's sync,
# and the pipe.
#
# A fourth number is the doubt: how far off, in milliseconds, the three may
# be. It is zero unless
#   - the program was not asleep when its clock was read. The clock of
#     another process moves only at a tick while that process runs;
#   - the driver lost its processor inside the span, or slept half way
#     through a request longer than the pipe. Its wait may then overlap the
#     program's work, and a wait that delays nothing must not be taken off
#     the wall time;
#   - the program and the driver both waited. A program that loses its
#     processor right after its reply waits while the driver waits to read
#     that reply, and the two waits count the same time twice: at most the
#     smaller of them;
#   - the processor time is more than the wall time less the wait leaves.
# The report leaves out a sample whose doubt is above `DOUBT` of its wall
# time: a few milliseconds spoil a signature and leave a tree untouched.
PARTS = ("_ms", "_cpu_ms", "_wait_ms")
DOUBT = 0.01
TICK = 10.0     # milliseconds: no kernel in use ticks more slowly
PIPE = 1 << 20  # bytes asked for each program's input pipe: every request line but the megabyte document fits


def ready(fd):
    """Nanoseconds a task was ready to run and had no processor (Linux).
    `fd` is its open /proc/PID/schedstat."""
    return int(os.pread(fd, 64, 0).split()[1])


def asleep(fd):
    """Whether a process sleeps or has ended (Linux). `fd` is its open
    /proc/PID/stat. The processor-time clock of another process moves only
    at a tick while that process runs, so it is exact only for a process
    that sleeps."""
    return os.pread(fd, 512, 0).rpartition(b") ")[2][:1] in (b"S", b"Z")


def preempted():
    """How often the driver lost its processor without asking. A driver that
    only waits its turn after a sleep delays the reply it reads. One that is
    preempted may wait while the program works, and that wait delays nothing."""
    return resource.getrusage(resource.RUSAGE_THREAD).ru_nivcsw


OWN = os.open("/proc/self/schedstat", os.O_RDONLY)


def put(record, name, timing):
    """One sample."""
    for suffix, value in zip(PARTS + ("_doubt_ms",), timing):
        record[name + suffix] = value


def add(record, name, timing):
    """One more sample of a series. `_doubt_ms` holds the doubts that are
    not zero, by the sample's place in the series."""
    for suffix, value in zip(PARTS, timing):
        record.setdefault(name + suffix, []).append(value)
    doubts = record.setdefault(name + "_doubt_ms", {})
    if timing[3]:
        doubts[str(len(record[name + "_ms"]) - 1)] = timing[3]


def tally(total, timing):
    """Count, sums and maxima over every request, kept as a sample or not.
    Requests in doubt are counted and stay out of the sums."""
    wall, cpu, wait, doubt = timing
    sure = doubt <= DOUBT * wall
    total["n"] = total.get("n", 0) + 1
    total["in_doubt"] = total.get("in_doubt", 0) + (not sure)
    for name, value in (("cpu_ms", cpu), ("elapsed_ms", wall - wait)) if sure else ():
        total[name] = round(total.get(name, 0) + value, 3)
        total["max_" + name] = round(max(total.get("max_" + name, 0), value), 3)


class Process:
    """One native process. Pin to CPU unless the caller gives a set of CPUs."""

    def __init__(self, exe, *args, cpus=None):
        self.errors = tempfile.TemporaryFile()
        self.started = time.perf_counter()
        self.proc = subprocess.Popen(
            [str(BIN / exe), *map(token, args)], text=True, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=self.errors,
            preexec_fn=lambda: os.sched_setaffinity(0, cpus or {CPU}))
        # Room for a whole request line, so the driver does not sleep half way through writing one.
        # A system that grants less keeps its own size, and `ask` marks the requests that do not fit.
        try:
            fcntl.fcntl(self.proc.stdin, fcntl.F_SETPIPE_SZ, PIPE)
        except OSError:
            pass
        self.room = fcntl.fcntl(self.proc.stdin, fcntl.F_GETPIPE_SZ)
        # Linux: the CPU-time clock of another process, user and system together.
        self.clock = (~self.proc.pid << 3) | 2
        self.queue = os.open(f"/proc/{self.proc.pid}/schedstat", os.O_RDONLY)
        self.state = os.open(f"/proc/{self.proc.pid}/stat", os.O_RDONLY)
        # The driver's waits and preemptions count from here: starting the program is the driver's work.
        self.own, self.switches, self.fresh = ready(OWN), preempted(), True

    def spent(self):
        """Nanoseconds the program was on a processor, nanoseconds it waited
        for one, and nanoseconds the driver waited for one."""
        return time.clock_gettime_ns(self.clock), ready(self.queue), ready(OWN)

    def mark(self):
        """The start of a timed span."""
        switches, slept = preempted(), asleep(self.state)
        return switches, slept, time.perf_counter(), *self.spent()

    def since(self, switches, slept, start, cpu, waited, own, spilled=False):
        """The timing since a mark. The program's state is read before its
        clock: asleep now, it stays asleep until the next request, so the
        clock is exact. The counters are read inside the timed span, so no
        wait is counted that the wall time does not cover."""
        limit = time.perf_counter() + 0.005
        while not (sleeps := asleep(self.state)) and time.perf_counter() < limit:
            pass
        now_cpu, now_waited, now_own = self.spent()
        wall = (time.perf_counter() - start) * 1000
        cpu, waited, own = (now_cpu - cpu) / 1e6, (now_waited - waited) / 1e6, (now_own - own) / 1e6
        wait = waited + own
        doubt = TICK * ((not slept) + (not sleeps)) + min(waited, own)
        doubt += own * (spilled or preempted() != switches)
        doubt += max(0.0, cpu - (wall - wait))
        return round(wall, 3), round(cpu, 3), round(wait, 3), round(doubt, 3)

    def settle(self):
        """A new program is still starting when its first request is ready.
        Wait until it sleeps, so that the span holds the request alone."""
        limit = time.perf_counter() + 5
        while self.fresh and not asleep(self.state) and time.perf_counter() < limit:
            time.sleep(0.0002)
        self.fresh = False

    def send(self, *words):
        """Write one request line. True when it is longer than the pipe: the
        driver then sleeps half way through it, as it does when preempted."""
        line = " ".join(map(token, words)) + "\n"
        self.proc.stdin.write(line)
        self.proc.stdin.flush()
        return len(line) > self.room

    def reply(self):
        line = self.proc.stdout.readline()
        if not line.endswith("\n"):
            self.errors.seek(0)
            raise Stopped(self.errors.read().decode(errors="replace").strip()[-400:])
        return line[:-1]

    def ask(self, *words):
        """The reply and the timing of this one request."""
        self.settle()
        mark = self.mark()
        spilled = self.send(*words)
        answer = self.reply()
        return answer, self.since(*mark, spilled)

    def greeting(self):
        """The first line and the timing since the process was started."""
        answer = self.reply()
        return answer, self.since(self.switches, True, self.started, 0, 0, self.own)

    def memory(self):
        status = Path(f"/proc/{self.proc.pid}/status").read_text()
        fields = dict(line.split(":", 1) for line in status.splitlines())
        return {"rss_kib": int(fields["VmRSS"].split()[0]),
                "peak_kib": int(fields["VmHWM"].split()[0]),
                "threads": int(fields["Threads"])}

    def close(self):
        """End of input ends the session. The peak is the high-water mark of
        the program's own memory, read while it still waits for input: the
        figure `wait4` returns also counts the driver's pages from before
        the program replaced it. None when the program has already ended."""
        try:
            peak = self.memory()["peak_kib"]
        except KeyError:
            peak = None
        if self.proc.stdin:
            self.proc.stdin.close()
        _, status, usage = os.wait4(self.proc.pid, 0)
        self.proc.returncode = os.waitstatus_to_exitcode(status)
        self.proc.stdout.close()
        self.errors.close()
        os.close(self.queue)
        os.close(self.state)
        return {"exit": self.proc.returncode, "peak_kib": peak,
                "user_s": round(usage.ru_utime, 3), "system_s": round(usage.ru_stime, 3),
                "preempted": usage.ru_nivcsw,
                "wall_ms": round((time.perf_counter() - self.started) * 1000, 3)}

    def kill(self):
        if self.proc.returncode is None and self.proc.poll() is None:
            self.proc.kill()
            self.proc.wait()


class Root:
    """One disposable key and its publisher directory."""

    def __init__(self, profile, seed=None):
        self.profile = profile
        self.depth, self.width, self.height, self.leaves, self.blocks = cylor.decode_profile(profile)
        self.seed = seed or secrets.token_bytes(64)
        self.home = Path(tempfile.mkdtemp(dir=STORE))
        self.path = self.home / "publisher"
        self.session = None

    def create(self):
        p = Process("cylorRef", "create", "publisher", self.path, self.profile)
        p.send(self.seed)
        answer, timing = p.greeting()
        self.key = bytes.fromhex(answer.removeprefix("key "))
        assert len(self.key) == cylor.sizes(self.profile)[0]
        return {**dict(zip(("ms", "cpu_ms", "wait_ms", "doubt_ms"), timing)), **p.close()}

    def open(self):
        self.session = p = Process("cylorRef", "open", "publisher", self.path, self.key)
        p.send(self.seed)
        answer, timing = p.greeting()
        assert answer == "key " + self.key.hex(), answer
        return timing

    def plain(self, doc, context=CONTEXT):
        """The signature, or the reply that is none, and the timing."""
        answer, timing = self.session.ask("plain", context, doc)
        return (bytes.fromhex(answer.removeprefix("signature ")) if answer.startswith("signature ")
                else answer), timing

    def state(self):
        words = self.session.ask("state")[0].split()
        return {"next": words[1], "signing_calls": int(words[2]),
                "certificate_bytes": [len(c) // 2 for c in words[3:]]}

    def size(self):
        return (self.path / "current").stat().st_size

    def close(self):
        usage, self.session = self.session.close(), None
        assert usage["exit"] == 0, usage
        return usage

    def discard(self):
        if self.session:
            self.session.kill()
        shutil.rmtree(self.home, ignore_errors=True)

    def __enter__(self):
        return self

    def __exit__(self, *error):
        self.discard()


def frontier(root):
    """The durable branch: the active digits, the innermost counter, and the bytes around them."""
    raw = (root.path / "current").read_bytes()
    body = raw[64:]
    assert hashlib.sha3_512(body).digest() == raw[:64], "damaged image"
    scope = cylor.B(cylor.F(b"local-publisher-v2", root.key))
    assert body.startswith(scope), "another key's store"
    pos = len(scope) + 8
    cert = 68 + sum(cylor.sizes(root.profile)[2:])
    certs = []
    while body[pos] == 1:
        certs.append(body[pos + 1:pos + 1 + cert])
        pos += 1 + cert
    assert body[pos] == 0
    counter = int.from_bytes(body[pos + 1:pos + 5], "big")
    active = tuple(int.from_bytes(c[:4], "big") for c in certs)
    return active, counter, certs, body[:len(scope) + 8], body[pos + 5:]


def jump(root, keep, counter):
    """Fixture. Move the durable counter of a closed, disposable store forward.

    Keeps the first `keep` active slots with their certificates and sets the
    counter of the slot below them. It refuses to move back, so every
    position it passes is burned and none is used twice. What it skips: the
    signatures at the passed positions and the slots they would have opened.
    """
    assert root.session is None, "close the publisher first"
    guard = os.open(root.path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        active, old, certs, head, rows = frontier(root)
        before = active + (old,)
        after = active[:keep] + (counter,)
        assert keep <= len(active) and counter <= root.width
        assert after >= before[:keep + 1] and (keep == len(active) or counter > active[keep]), \
            f"{before} to {after} is not forward"
        body = head + b"".join(b"\x01" + c for c in certs[:keep]) + b"\x00" + cylor.U32(counter) + rows
        pending = root.path / "pending"
        with open(pending, "wb") as f:
            f.write(hashlib.sha3_512(body).digest() + body)
            f.flush()
            os.fsync(f.fileno())
        os.replace(pending, root.path / "current")
        os.fsync(guard)
    finally:
        os.close(guard)

    def ordinal(tip):
        return sum(digit * root.width ** (root.depth - 1 - k) for k, digit in enumerate(tip))

    def slots(m):
        return sum(-(-m // root.width ** k) for k in range(1, root.depth))

    first, last = ordinal(before), ordinal(after)
    return {"from": "/".join(map(str, before)), "to": "/".join(map(str, after)),
            "skipped_positions": last - first,
            "skipped_slot_setups": slots(last) - slots(first)}


def offline(root, items, repeat=1):
    """Verify (context, document, signature, expected address) in a separate
    process that holds only the public key."""
    v = Process("cylorRef", "offline", root.key)
    try:
        samples = {}
        for context, doc, sig, address in items:
            for _ in range(repeat):
                answer, timing = v.ask("verify", context, doc, sig)
                assert answer == "valid " + "/".join(map(str, address)), answer[:80]
                add(samples, "verify", timing)
        return samples, v.close()
    finally:
        v.kill()


def model_accepts(root, items):
    """The independent Python model returns the same address."""
    for context, doc, sig, address in items:
        assert cylor.verify(root.key, context, doc, sig) == tuple(address)
    return len(items)


def series(*args, lines=()):
    """Run cylorBench and collect its reply lines."""
    p = Process("cylorBench", *args)
    try:
        for line in lines:
            p.send(line)
        p.proc.stdin.close()
        p.proc.stdin = None
        out = {}
        for line in p.proc.stdout:
            kind, name, *values = line.split()
            if kind == "series":
                out[name] = {"per": int(values[0]), "ns": list(map(int, values[1:]))}
            else:
                out.setdefault("resident_kib", {})[name] = int(values[0])
        assert p.close()["exit"] == 0
        return out
    finally:
        p.kill()


def isolated_verify(root, context, doc, sig, count=20):
    return series("v3", count, lines=[root.key, context, doc, sig])["v3-verify"]["ns"]


def layout(profile):
    """Calculated from the profile byte alone."""
    d, b, h, s, g = cylor.decode_profile(profile)
    key, sig, descriptor, xmss = cylor.sizes(profile)
    return {"depth": d, "width": b, "height": h, "trees_per_slot": g, "capacity_log2": d * int(math.log2(b)),
            "key_bytes": key, "signature_bytes": sig, "certificate_bytes": 68 + xmss + descriptor,
            "signer_store_bytes": 64 + 8 + 59 + key + 8 + (d - 1) * (69 + xmss + descriptor) + 5 + 8,
            "tree_cache_payload_bytes": d * g * 64 * (2 * s - 1), "worst_links": d * b}


# ------------------------------------------------------------------ cases --

def unit(out, scale=1, **_):
    """Isolated timings. No store, no allocator session, no line protocol."""
    seed = secrets.token_bytes(64)
    timings = out["isolated"] = {}
    for args in [("digests", 20 // scale, 20000), ("links", 20 // scale, 20000), ("leaves", 64 // scale),
                 ("trees", 1, max(1, 5 // scale)), ("xmss", 1, 256 // scale)]:
        note("isolated", *args)
        timings.update(series(*args, lines=[seed]))
    if scale == 1:
        # Time the chain part of a restart separately from XMSS tree generation.
        out["checkpoint_rebuild_ns"] = {}
        for profile in [0x00, 0x01, 0x11, 0x12, 0x20, 0x21, 0x22, 0x23, 0x30, 0x07, 0x0b]:
            note("isolated checkpoints", hex(profile))
            out["checkpoint_rebuild_ns"][f"0x{profile:02x}"] = series(
                "checkpoints", profile, 5, lines=[seed])["checkpoints"]["ns"]
    for size in (9161, 28137):
        for name, value in series("codec", size, 20 // scale).items():
            timings[f"{name}-{size}"] = value
    out["facts"] = {"series": sorted(timings)}
    out["covers"] = ("cylorBench in one process: provider calls, one disclosure link with its framing, "
                     "one leaf, one height-10 tree, XMSS on a block whose leaves the fixture picks")


def sign(out, profile, keys=3, sweep=None, sample=1, anchor=False, **_):
    """Root generation and the first signature of every key. Then a gapless
    run of plain signatures on the first key, and one plain restart on each
    of the others."""
    d, b, h, s, g = cylor.decode_profile(profile)
    last = b ** d if sweep is None else min(sweep, b ** d)
    out.update(facts={"layout": layout(profile)}, keys=[])
    for index in range(keys):
        with Root(profile) as root:
            note(f"0x{profile:02x} key {index}: create")
            entry = {"create": root.create(), "store_bytes_created": root.size()}
            put(entry, "open", root.open())
            entry["opened"] = root.session.memory()
            first, timing = root.plain(document(0))
            put(entry, "first", timing)
            entry["after_first"] = root.session.memory()
            entry["state_after_first"] = root.state()
            entry["store_bytes_after_first"] = root.size()
            assert len(first) == cylor.sizes(profile)[1]
            kept = [(0, first)]
            if index == 0:
                note(f"0x{profile:02x} gapless run to ordinal {last}")
                run = out["run"] = {"resident": [], "signatures": 0, "steady": {}}
                for o in range(1, last + 1):
                    sig, timing = root.plain(document(o))
                    if o == b ** d:
                        assert sig == "exhausted", sig
                        put(run, "exhausted", timing)
                        break
                    run["signatures"] += 1
                    kind = event(o, profile)
                    if kind == "steady":
                        tally(run["steady"], timing)
                    # A long run keeps every `sample`-th steady signature and each of the others.
                    if sample == 1 or kind != "steady" or o % sample == 0 or o == last:
                        add(run, "sign", timing)
                        kept.append((o, sig))
                    if o % b == 0:
                        run["resident"].append([o, root.session.memory()["rss_kib"]])
                    if o % 20000 == 0:
                        note(f"  ordinal {o}")
                run["resident"].append([run["signatures"], root.session.memory()["rss_kib"]])
                run["state"] = root.state()
                run["store_bytes"] = root.size()
                run["threads"] = root.session.memory()["threads"]
            else:
                # A plain restart: every certificate is in the store, no slot is new.
                entry["first_signer"] = root.close()
                put(entry, "reopen", root.open())
                sig, timing = root.plain(document(1))
                put(entry, "restart", timing)
                kept.append((1, sig))
                entry["after_restart"] = root.session.memory()
                entry["state_after_restart"] = root.state()
            entry["signer"] = root.close()
            items = [(CONTEXT, document(o), sig, digits(o, d, b)) for o, sig in kept]
            verified, entry["verifier"] = offline(root, items)
            checked = model_accepts(root, items[::max(1, len(items) // 200)] + items[-1:])
            if index == 0:
                # `sign` sample i is ordinal verified_ordinals[i + 1]; `verify` sample i is verified_ordinals[i].
                run.update(verified_ordinals=[o for o, _ in kept], **verified, model_accepted=checked,
                           events=[[o, event(o, profile)] for o, _ in kept[1:] if event(o, profile) != "steady"],
                           isolated_verify_ns={str(o): isolated_verify(root, CONTEXT, document(o), sig)
                                               for o, sig in (kept[0], kept[-1])})
            else:
                entry.update({"first_" + name: values.get("0", 0) if isinstance(values, dict) else values[0]
                              for name, values in verified.items()})
            out["keys"].append(entry)
    facts = out["facts"]
    facts.update(store_bytes_created=out["keys"][0]["store_bytes_created"],
                 store_bytes_after_first=out["keys"][0]["store_bytes_after_first"],
                 calls_for_first=out["keys"][0]["state_after_first"]["signing_calls"],
                 certificate_bytes=out["keys"][0]["state_after_first"]["certificate_bytes"],
                 run_signatures=out["run"]["signatures"], run_events=out["run"]["events"],
                 run_end=out["run"]["state"]["next"], run_calls=out["run"]["state"]["signing_calls"],
                 run_store_bytes=out["run"]["store_bytes"], exhausted="exhausted_ms" in out["run"],
                 threads=out["run"]["threads"],
                 calls_for_restart=sorted({e["state_after_restart"]["signing_calls"]   # counted per process
                                           for e in out["keys"] if "state_after_restart" in e}))
    assert facts["store_bytes_after_first"] == facts["layout"]["signer_store_bytes"]
    if anchor:
        out["published_vector"] = published_vector()
        facts["published_vector"] = "reproduced"


def published_vector():
    """The v3 §9 vector through the same executable and store."""
    with Root(0x22, PUBLIC_SEED) as root:
        note("0x22 public seed: published vector")
        out = {"create": root.create(), "root": PUBLISHED["root"],
               "signature_sha512": PUBLISHED["signature_sha512"]}
        assert hashlib.sha3_512(cylor.F(b"root", root.key)).hexdigest() == PUBLISHED["root"]
        root.open()
        sig, timing = root.plain(PUBLISHED["document"], PUBLISHED["context"])
        put(out, "first", timing)
        root.close()
        assert hashlib.sha512(sig).hexdigest() == PUBLISHED["signature_sha512"]
        return out


def far(out, profile, **_):
    """Fixture runs: every upper rollover and the last address of the root."""
    d, b, h, s, g = cylor.decode_profile(profile)
    out.update(facts={"layout": layout(profile), "upper": []}, upper=[])
    for k in range(2, d):
        # Ordinal b^k: the lowest k slots are new, so k - 1 upper levels roll over.
        with Root(profile) as root:
            note(f"0x{profile:02x} upper rollover at {b}^{k}")
            part = {"levels": k - 1, "ordinal": b ** k, "create": root.create(), "jumps": []}
            out["upper"].append(part)
            add(part, "open", root.open())
            _, timing = root.plain(document(0))
            put(part, "first", timing)
            root.close()
            # Put b - 1 into each of the levels d-k .. d-2, one level and one restart at a time.
            for level in range(d - k, d - 1):
                part["jumps"].append(jump(root, level, b - 1))
                add(part, "open", root.open())
                start = b ** k - b ** (d - 1 - level)
                sig, timing = root.plain(document(start))
                if level < d - 2:
                    add(part, "restart", timing)
                    root.close()
            put(part, "restart_rollover", timing)
            kept = [(start, sig)]
            for o in range(start + 1, b ** k):
                sig, timing = root.plain(document(o))
                add(part, "fill", timing)
            kept.append((b ** k - 1, sig))
            calls = root.state()["signing_calls"]
            sig, timing = root.plain(document(b ** k))
            put(part, "upper_rollover", timing)
            kept.append((b ** k, sig))
            part["upper_rollover_calls"] = root.state()["signing_calls"] - calls
            for o in range(b ** k + 1, b ** k + 9):
                sig, timing = root.plain(document(o))
                add(part, "after", timing)
            kept.append((b ** k + 8, sig))
            part["resident"] = root.session.memory()
            part["signer"] = root.close()
            items = [(CONTEXT, document(o), sig, digits(o, d, b)) for o, sig in kept]
            part["verified_ordinals"] = [o for o, _ in kept]
            part.update(offline(root, items)[0])
            part["model_accepted"] = model_accepts(root, items)
            out["facts"]["upper"].append({
                "levels": k - 1, "jumps": part["jumps"], "ordinal": b ** k,
                "address": "/".join(map(str, digits(b ** k, d, b))), "calls": part["upper_rollover_calls"],
                "differs": "the process started after the last jump, so the slot that certifies the "
                           "new ones is not in its cache and the rollover builds it too"})
    with Root(profile) as root:
        note(f"0x{profile:02x} last address")
        part = out["last"] = {"create": root.create(), "jumps": [jump(root, 0, b - 1)]}
        for level in range(d):
            add(part, "open", root.open())
            address = (b - 1,) * (level + 1) + (0,) * (d - level - 1)
            o = sum(x * b ** (d - 1 - k) for k, x in enumerate(address))
            sig, timing = root.plain(document(o))
            add(part, "restart", timing)
            if level == d - 1:
                answer, timing = root.plain(document(o + 1))
                assert answer == "exhausted", answer
                put(part, "exhausted", timing)
                part["state"] = root.state()
            root.close()
            if level < d - 1:
                part["jumps"].append(jump(root, level + 1, b - 1))
        item = (CONTEXT, document(o), sig, address)
        verified, part["verifier"] = offline(root, [item], repeat=30)
        part.update(verified)
        part["model_accepted"] = model_accepts(root, [item])
        part["isolated_verify_ns"] = isolated_verify(root, *item[:3])
        out["facts"]["last"] = {"jumps": part["jumps"], "address": "/".join(map(str, address)),
                                "links": d * b, "then": "exhausted", "state": part["state"]["next"]}


def tall(out, profile, part, count=8, **_):
    """One whole tree of height 16 or 20 through the normal paths. `late`
    moves the counter of a second key to the end of the tree first."""
    d, b, h, s, g = cylor.decode_profile(profile)
    assert d == 1 and g == 1
    out["facts"] = {"layout": layout(profile), "part": part, "trees_built": 2,
                    "built": f"one height-{h} tree, once for the key and once for the signing cache"}
    with Root(profile) as root:
        note(f"0x{profile:02x} {part}: create")
        out["create"] = root.create()
        note(f"  created in {out['create']['ms'] / 1000:.0f} s")
        start = 0
        if part == "late":
            start = b - count
            out["jump"] = out["facts"]["jump"] = jump(root, 0, start)
        put(out, "open", root.open())
        out["opened"] = root.session.memory()
        kept = []
        for o in range(start, start + count):
            sig, timing = root.plain(document(o))
            add(out, "sign", timing)
            kept.append((o, sig))
            if o == start:
                out["after_first"] = root.session.memory()
                note(f"  first signature in {timing[0] / 1000:.0f} s, "
                     f"resident {out['after_first']['rss_kib']} KiB")
        if part == "late":
            answer, timing = root.plain(document(b))
            assert answer == "exhausted", answer
            put(out, "exhausted", timing)
        out["state"] = root.state()
        out["signer"] = root.close()
        items = [(CONTEXT, document(o), sig, (o,)) for o, sig in kept]
        out["verified_ordinals"] = [o for o, _ in kept]
        verified, out["verifier"] = offline(root, items)
        out.update(verified)
        out["model_accepted"] = model_accepts(root, items[:2] + items[-2:])
        out["isolated_verify_ns"] = isolated_verify(root, *items[-1][:3], count=5)
        out["facts"].update(positions=[start, start + count - 1], calls=out["state"]["signing_calls"],
                            end=out["state"]["next"])


def history(out, profile, records=256, gaps=(1, 4, 16, 64, 254), repeat=5, size=32, **_):
    """Publication, a full audit in both retention modes, bridges and comparison."""
    out["facts"] = {"layout": layout(profile), "records": records, "document_bytes": size,
                    "application_bytes": len(APP)}
    docs = [document(k, size) for k in range(records)]
    with Root(profile) as root:
        note(f"0x{profile:02x} history: publish {records}")
        out["create"] = root.create()
        put(out, "open", root.open())
        p = root.session
        packages, out["publisher_store_bytes"], out["publisher_resident"] = [], [root.size()], []
        for k, doc in enumerate(docs):
            answer, timing = p.ask("publish", APP, k, doc)
            packages.append(bytes.fromhex(answer.removeprefix("package ")))
            add(out, "publish", timing)
            out["publisher_store_bytes"].append(root.size())
            if k & (k + 1) == 0 or k == records - 1:
                out["publisher_resident"].append([k + 1, p.memory()["rss_kib"]])
        calls = root.state()["signing_calls"]
        answer, timing = p.ask("publish", APP, records - 1, docs[-1])
        put(out, "retry", timing)
        assert answer == "package " + packages[-1].hex() and root.state()["signing_calls"] == calls
        skips = []
        for k in range(records):
            answer, timing = p.ask("recover", APP, k)
            row = answer.split()
            assert row[1] == packages[k].hex()
            skips.append(bytes.fromhex(row[2]))
            add(out, "recover", timing)
        out["publisher"] = root.close()

        model = History(root.key, APP)
        for k in sorted({0, 1, records // 2, records - 1}):
            entry = model.inspect(Record(docs[k], packages[k]))
            assert entry.k == k and entry.skip == skips[k]

        def reader(mode, name, *words):
            r = Process("cylorRef", mode, "reader", root.home / name, root.key, APP, *words)
            answer, timing = r.greeting()
            assert answer == "reader", answer
            return r, timing

        for retention in ("compact", "archive"):
            note(f"  audit, {retention}")
            part = out[retention] = {"store_bytes": []}
            r, timing = reader("create", retention, retention)
            put(part, "create", timing)
            for doc, package in zip(docs, packages):
                answer, timing = r.ask("receive", doc, package, "-", "f")
                assert answer == "linked", answer
                add(part, "receive", timing)
                part["store_bytes"].append((root.home / retention / "current").stat().st_size)
            state = r.ask("state")[0].split()
            assert state[1] == str(records) and state[4:6] == [str(records), "1"], state
            part["kept"] = int(state[-1])
            part["reader"] = r.close()
            r, timing = reader("open", retention, retention)
            put(part, "reopen", timing)
            assert r.ask("state")[0].split() == state
            part["reopened"] = r.close()

        note("  bridges")
        out["bridge"] = {}
        v = Process("cylorRef", "offline", root.key)
        first = (docs[0], packages[0])
        for gap in (0, *[g for g in gaps if g <= records - 2]):
            part = out["bridge"][str(gap)] = {}
            later = (docs[gap + 1], packages[gap + 1])
            proof = b"".join(skips[1:gap + 1])
            part["bridge_bytes"] = len(proof)
            for attempt in range(repeat):
                r, _ = reader("create", f"bridge-{gap}-{attempt}", "compact")
                assert r.ask("receive", *first, "-", "-")[0] == "linked"
                if gap and attempt == 0:
                    assert r.ask("receive", *later, "-", "-")[0] == "gap"
                    assert r.ask("receive", *later, proof, "f")[0] == "incomplete"
                answer, timing = r.ask("receive", *later, proof if gap else "-", "-")
                assert answer == ("bridged" if gap else "linked"), answer
                add(part, "receive", timing)
                state = r.ask("state")[0].split()
                assert state[4:6] == (["1", "0"] if gap else ["2", "1"]), state
                r.close()
                answer, timing = v.ask("compare", APP, *first, *later, proof if gap else "-")
                assert answer == "agree", answer
                add(part, "compare", timing)
            assert model.compare(Record(*first), Record(*later), proof if gap else None) == "agree"
        for k in range(min(records, 50)):
            answer, timing = v.ask("inspect", APP, docs[k], packages[k])
            assert answer.split()[:2] == ["verified", str(k)], answer[:60]
            add(out, "inspect", timing)
        out["verifier"] = v.close()

    # The first publication also installs the certificates of the path, once.
    per = {name: sorted({b - a for a, b in zip(sizes, sizes[1:])})
           for name, sizes in [("publisher", out["publisher_store_bytes"][1:]),
                               ("archive", out["archive"]["store_bytes"])]}
    out["facts"].update(
        package_bytes=len(packages[0]), skip_bytes=len(skips[0]),
        publisher_new_bytes=out["publisher_store_bytes"][0],
        publisher_fixed_bytes=out["publisher_store_bytes"][1] - per["publisher"][0],
        publisher_bytes_per_record=per["publisher"],
        archive_bytes_per_record=per["archive"], archive_first_bytes=out["archive"]["store_bytes"][0],
        compact_bytes=sorted(set(out["compact"]["store_bytes"])),
        kept={"compact": out["compact"]["kept"], "archive": out["archive"]["kept"]},
        bridge_bytes={gap: part["bridge_bytes"] for gap, part in out["bridge"].items()},
        signing_calls=calls)


def payload(out, profile=0x01, sizes=(0, 32, 1024, 16384, 65536, 262144, 1048576), repeat=5, **_):
    """Plain signatures and offline verification by document length."""
    out.update(facts={"layout": layout(profile), "context_bytes": len(CONTEXT)}, sizes={})
    with Root(profile) as root:
        out["create"] = root.create()
        root.open()
        root.plain(document(0))
        for size in sizes:
            note(f"  document of {size} bytes")
            part = out["sizes"][str(size)] = {}
            docs = [document(size + k, size) for k in range(repeat)]
            try:
                items = []
                for doc in docs:
                    address = (int(root.state()["next"]),)
                    sig, timing = root.plain(doc)
                    add(part, "sign", timing)
                    items.append((CONTEXT, doc, sig, address))
                part["resident"] = root.session.memory()
                verified, part["verifier"] = offline(root, items)
                part.update(verified)
                part["model_accepted"] = model_accepts(root, items[:1])
            except Stopped as stopped:
                part["stopped"] = str(stopped)
                root.session.kill()
                root.session = None
                break
        if root.session:
            root.close()
    out["facts"]["sizes"] = {size: "stopped" if "stopped" in part else len(part["sign_ms"])
                             for size, part in out["sizes"].items()}


CASES = {
    "unit": (unit, {}, "isolated primitives, about 2 minutes"),
    **{f"sign-0x{p:02x}": (sign, {"profile": p, "sweep": n, "anchor": p == 0x22}, f"about {m} minutes")
       for p, n, m in [(0x00, None, 1), (0x01, None, 1), (0x11, 3 * 1024 + 16, 2), (0x12, 3 * 2048 + 16, 5),
                       (0x21, 3 * 1024 + 16, 3), (0x22, 3 * 2048 + 16, 7), (0x23, 2 * 4096 + 16, 12),
                       (0x30, 3 * 512 + 16, 3)]},
    **{f"far-0x{p:02x}": (far, {"profile": p}, f"fixture, about {m} minutes")
       for p, m in [(0x11, 1), (0x12, 2), (0x21, 2), (0x22, 4), (0x23, 8), (0x30, 3)]},
    "history-0x01": (history, {"profile": 0x01, "records": 512, "gaps": (1, 4, 16, 64, 256, 510)},
                     "about 4 minutes"),
    "history-0x22": (history, {"profile": 0x22, "records": 256}, "about 5 minutes"),
    "payload": (payload, {}, "about 1 minute"),
    "long-0x20": (sign, {"profile": 0x20, "keys": 1, "sweep": 512 ** 2 + 16, "sample": 251},
                  "larger: the upper rollover with no fixture, about 80 minutes on tmpfs"),
    "tall-0x07-early": (tall, {"profile": 0x07, "part": "early", "count": 256}, "larger: about 15 minutes"),
    "tall-0x07-late": (tall, {"profile": 0x07, "part": "late", "count": 256}, "larger: about 15 minutes"),
    "tall-0x0b-early": (tall, {"profile": 0x0B, "part": "early", "count": 32}, "larger: about 3.5 hours"),
    "tall-0x0b-late": (tall, {"profile": 0x0B, "part": "late", "count": 32}, "larger: about 3.5 hours"),
}
STANDARD = [name for name, (_, _, cost) in CASES.items() if "larger" not in cost]
QUICK = {
    "unit": (unit, {"scale": 4}),
    "sign-0x00": (sign, {"profile": 0x00, "keys": 2}),
    "sign-0x11": (sign, {"profile": 0x11, "keys": 1, "sweep": 1024 + 8}),
    "far-0x10": (far, {"profile": 0x10}),
    "history-0x00": (history, {"profile": 0x00, "records": 40, "gaps": (1, 8, 38), "repeat": 2}),
}


def environment():
    def run(*command, cwd=None):
        return subprocess.run(command, capture_output=True, text=True, cwd=cwd).stdout.strip()

    def read(path):
        return Path(path).read_text().strip() if Path(path).exists() else None

    info = {k.strip(): v for k, v in (line.split(":", 1) for line in open("/proc/cpuinfo") if ":" in line)}
    release = dict(line.strip().split("=", 1) for line in open("/etc/os-release") if "=" in line)
    # Retain the two-column layout used by the reports. Mount sources and
    # options can contain local account names and filesystem paths.
    fs = run("findmnt", "-n", "-o", "FSTYPE", "-T", str(STORE)).split()
    binaries = {exe: hashlib.sha256((BIN / exe).read_bytes()).hexdigest()
                for exe in ("cylorRef", "cylorBench") if (BIN / exe).exists()}
    return {
        "date": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "cpu": info["model name"].strip(), "cpus": os.cpu_count(),
        "performance_cpus": read("/sys/devices/cpu_core/cpus"),
        "efficiency_cpus": read("/sys/devices/cpu_atom/cpus"), "pinned_cpu": CPU,
        "governor": read(f"/sys/devices/system/cpu/cpu{CPU}/cpufreq/scaling_governor"),
        "memory_kib": int(read("/proc/meminfo").split()[1]),
        "os": release.get("PRETTY_NAME", "").strip('"'), "kernel": platform.release(),
        "machine": platform.machine(),
        "lean": run("lean", "--version", cwd=SECURITY / "lean"),
        "lake": run("lake", "--version", cwd=SECURITY / "lean"),
        "cc": run("cc", "--version").splitlines()[0], "openssl": run("openssl", "version"),
        "python": platform.python_version(),
        "build": "lake build, release: leanc -O3 -DNDEBUG, digest.c and local_store.c with -std=c11",
        "workers": "one: each request runs on one thread of one process, the driver waits for the reply",
        "driver_cpus": ",".join(map(str, sorted(os.sched_getaffinity(0)))),
        "commit": run("git", "rev-parse", "HEAD", cwd=SECURITY),
        "uncommitted": bool(run("git", "status", "--porcelain", "--", "lean", "model", cwd=SECURITY)),
        "binary_sha256": binaries,
        "store": {"kind": "cylorRef local store: one image, rewritten and synced on every commit",
                  "mount": "store " + (fs[-1] if fs else "unknown")},
        "payload": {"context_bytes": len(CONTEXT), "document_bytes": 32},
        "doubt_limit": DOUBT,
        "timing": {"_ms": "from the request to the whole reply, or from process start to the first line",
                   "_cpu_ms": "processor time of the reference process, user and system",
                   "_wait_ms": "the process, or the driver waiting for its reply, ready to run with no "
                               "processor: what other work on the machine cost",
                   "_doubt_ms": "how far off the three may be: the driver lost its processor inside the "
                                "span, the process was not asleep when its clock was read, the process "
                                "and the driver both waited, or the processor time is more than the span "
                                "leaves. A series lists only the "
                                f"samples whose doubt is not zero. Above {DOUBT:.0%} of the wall time the "
                                "report leaves the sample out"},
        "load_average": read("/proc/loadavg"),
    }


def compact_json(value, depth=0):
    """Indented objects, one line per list of plain values."""
    pad = " " * (depth + 1)
    if isinstance(value, dict) and value:
        rows = [f"{pad}{json.dumps(str(k))}: {compact_json(v, depth + 1)}" for k, v in value.items()]
        return "{\n" + ",\n".join(rows) + "\n" + " " * depth + "}"
    return json.dumps(value, separators=(", ", ": "))


def run_case(name, function, parameters, out):
    """Run one case and write its record. A case that stops early leaves
    what it measured in a `.partial.json` next to where the record would be."""
    started = time.perf_counter()
    env = environment()
    record = {"case": name, "parameters": dict(parameters), "environment": env}
    kind = env["store"]["mount"].split()[1] if env["store"]["mount"] else "unknown"
    path = out / (f"{name}.json" if function is unit else f"{name}.{kind}.json")
    out.mkdir(parents=True, exist_ok=True)
    try:
        function(record, **parameters)
    except BaseException as error:
        record["stopped"] = repr(error)
        path = path.with_suffix(".partial.json")
        raise
    finally:
        env["load_average_end"] = Path("/proc/loadavg").read_text().strip()
        record["seconds"] = round(time.perf_counter() - started, 1)
        path.write_text(compact_json(record) + "\n")
        note(f"{name}: {record['seconds']} s, wrote {path}")
    return record


def cpu_list(path):
    """The CPUs a sysfs list such as `0-7,16` names. None when the file is absent."""
    out = set()
    if Path(path).exists():
        for part in filter(None, Path(path).read_text().strip().split(",")):
            first, _, last = part.partition("-")
            out |= set(range(int(first), int(last or first) + 1))
    return out


def trusted(record, name, pick=None, part="_cpu_ms"):
    """The samples of a series, or the picked ones, less those in doubt: the report's rule.
    A single sample is a series of one. `elapsed` is the wall time less the wait."""
    wall, doubt = record[name + "_ms"], record.get(name + "_doubt_ms") or {}
    values = ([w - q for w, q in zip(wall, record[name + "_wait_ms"])] if part == "elapsed" else
              record[name + part]) if isinstance(wall, list) else [record[name + part]]
    if not isinstance(wall, list):
        wall, doubt = [wall], {"0": doubt or 0}
    return [values[i] for i in (range(len(wall)) if pick is None else pick)
            if doubt.get(str(i), 0) <= DOUBT * wall[i]]


def glance(records):
    """A few medians, enough to see how another machine compares. None where every sample is in doubt."""
    def median(values, scale=1.0):
        return round(statistics.median(values) / scale, 3) if values else None

    unit_, zero, two, far_, story = (records[name] for name in QUICK)
    iso, run, last = unit_["isolated"], zero["run"], far_["last"]
    made = zero["keys"][0]["create"]
    rollovers = [i for i, o in enumerate(two["run"]["verified_ordinals"][1:]) if event(o, 0x11) == "bottom-rollover"]
    return {
        "one disclosure link, isolated (us)": median(iso["link"]["ns"], 1000 * iso["link"]["per"]),
        "one XMSS leaf, isolated (ms)": median(iso["leaf"]["ns"], 1e6),
        "one height-10 tree, isolated (s)": median(iso["tree-root-h10"]["ns"], 1e9),
        "root generation 0x00 (s)": median([made["cpu_ms"]] * (made["doubt_ms"] <= DOUBT * made["ms"]), 1000),
        "first signature 0x00 (s)": median(trusted(zero["keys"][0], "first"), 1000),
        "first signature after a restart 0x00 (s)": median(trusted(zero["keys"][1], "restart"), 1000),
        "steady signature 0x00 (ms)": median(trusted(run, "sign")),
        "steady signature 0x00 with its store (ms)": median(trusted(run, "sign", part="elapsed")),
        "offline verification 0x00 (ms)": median(trusted(run, "verify", range(1, len(run["verify_ms"])))),
        "bottom rollover 0x11 (s)": median(trusted(two["run"], "sign", rollovers), 1000),
        "offline verification, last address of 0x10 (ms)": median(
            trusted(last, "verify", range(1, len(last["verify_ms"])))),
        "history publication, row 20 of 40 (ms)": median(trusted(story, "publish", range(16, 25))),
        "full audit per record, compact (ms)": median(trusted(story["compact"], "receive")),
        "bridge over 38 records (ms)": median(trusted(story["bridge"]["38"], "receive")),
    }


def quick(out, record):
    """Run the small cases. What must not vary is compared with the recorded
    facts and decides the exit status. The timings are shown next to the
    recorded machine's and decide nothing."""
    # A quick record is named apart, so it never replaces the full case of the same name.
    records = {name: run_case("quick-" + name, function, parameters, out)
               for name, (function, parameters) in QUICK.items()}
    found = json.loads(json.dumps({"facts": {name: r["facts"] for name, r in records.items()},
                                   "processor_ms": glance(records)}))
    path = DATA / "quick.json"
    if record:
        env = records["unit"]["environment"]
        found["recorded_on"] = {key: env[key] for key in ("date", "cpu", "os", "kernel", "lean", "commit")}
        path.write_text(compact_json(found) + "\n")
        print("recorded", path)
        return 0
    recorded = json.loads(path.read_text())
    print(f"\n{'processor time, median':50} {'here':>9} {'recorded':>9} {'ratio':>6}")
    for name, here in found["processor_ms"].items():
        there = recorded["processor_ms"][name]
        if here is None or there is None:       # every sample in doubt, here or when it was recorded
            print(f"{name:50} {here or '-':>9} {there or '-':>9} {'-':>6}")
        else:
            print(f"{name:50} {here:9.3f} {there:9.3f} {here / there:6.2f}")
    different = [(name, key) for name, facts in recorded["facts"].items()
                 for key in sorted(set(facts) | set(found["facts"][name]))
                 if facts.get(key) != found["facts"][name].get(key)]
    for name, key in different:
        print(f"DIFFERENT {name} {key}: here {found['facts'][name].get(key)!r}, "
              f"recorded {recorded['facts'][name].get(key)!r}")
    count = sum(len(facts) for facts in recorded["facts"].values())
    print(f"\nfacts: {count - len(different)} of {count} equal to {path.relative_to(SECURITY.parent)}")
    return 1 if different else 0


def main():
    global CPU, STORE
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["list", "run", "quick"])
    parser.add_argument("cases", nargs="*", help="case names, or 'standard'")
    parser.add_argument("--record", action="store_true", help="quick: write the facts instead of comparing")
    parser.add_argument("--cpu", type=int, help="CPU to pin to (default: the last performance core)")
    parser.add_argument("--store", type=Path, default=SECURITY / ".build/bench/store",
                        help="directory for the disposable stores: its filesystem is what gets measured")
    parser.add_argument("--out", type=Path, help="directory for the records (default: "
                        "security/.build/bench/results, and security/.build/bench/quick for quick)")
    args = parser.parse_args()
    if args.command == "list":
        for name, (_, _, cost) in CASES.items():
            print(f"{name:18} {cost}")
        return
    allowed = os.sched_getaffinity(0)
    fast, slow = (cpu_list(f"/sys/devices/{kind}/cpus") & allowed for kind in ("cpu_core", "cpu_atom"))
    CPU = args.cpu if args.cpu is not None else max(fast or allowed)
    # The driver hashes too (the Python model checks signatures). Keep it off
    # the measured CPU, and off every performance core where there are two kinds.
    others = (slow or allowed) - {CPU}
    if not others:
        sys.exit("the driver needs a processor of its own, next to the one it measures on: allow two or more")
    os.sched_setaffinity(0, others)
    STORE = args.store
    STORE.mkdir(parents=True, exist_ok=True)
    if args.command == "quick":
        sys.exit(quick(args.out or SECURITY / ".build/bench/quick", args.record))
    names = STANDARD if args.cases == ["standard"] else args.cases
    for name in names:
        function, parameters, _ = CASES[name]
        run_case(name, function, parameters, args.out or SECURITY / ".build/bench/results")


if __name__ == "__main__":
    main()
