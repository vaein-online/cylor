"""Turn the recorded benchmark cases into the summary and the report's tables.

    python3 -B security/model/bench_report.py            # rewrite summary.json and the tables
    python3 -B security/model/bench_report.py --check    # fail if either is out of date

Reads the cases, pauses.json, upper.json and tall/ under security/bench. Writes
security/bench/summary.json and every block of security/BENCHMARK.md that
stands between `<!-- table NAME -->` and `<!-- end -->`.

Three words carry the timings. `cpu` is processor time of the reference
process. `elapsed` is request to reply, less the time the process or the
driver was ready and had no processor: what a quiet machine would show.
`blocked` is the part of `elapsed` that is not `cpu`: the store's write and
sync, the pipe, and the driver reading the reply.
"""
import json
import math
import re
import statistics
import sys

import bench_tall
import cylor
from bench_reference import compact_json, digits, event, layout
from bench_tables import DATA, SECURITY, SUMMARY, num, table
from bench_pauses import MODES, PROFILES, UPPER

CASES = DATA / "cases"
REPORT = SECURITY / "BENCHMARK.md"
P95, P99 = 100, 500      # fewest samples that support the quantile
DOUBT = 0.01             # as the driver's: a sample whose doubt is above this share of its wall time is left out

SKIPPED = [
    {"run": "a gapless run to the end of any root above 2^10 signatures",
     "why": "`0x11` alone needs 2^20 signatures and 1,023 rollovers, about three hours of processor time",
     "instead": "`far-*` reaches the last address with the fixture; `long-0x20` signs 262,160 in a row"},
    {"run": "the upper rollover of `0x21`, `0x22`, `0x23` and `0x30` on the normal path",
     "why": "`0x22` reaches ordinal 4,194,304 after 2,047 bottom rollovers, over ten hours of processor time",
     "instead": "`far-*` with the fixture; `long-0x20` reaches its own at ordinal 262,144 with no fixture"},
    {"run": "any other profile with trees of height 16 or 20: several to a slot (`0x08`, `0x0c`, ...) or below "
            "a root (`0x17`, `0x1b`, ...)",
     "why": "every slot costs each of its trees, about six minutes or over an hour apiece",
     "instead": "`tall-0x07` and `tall-0x0b` build one whole tree each; `units` has the cost per tree"},
    {"run": "positions in the middle of a height-16 or height-20 tree",
     "why": "verification grows by a link per position and the signer repeats every 32 positions",
     "instead": "`tall-*` signs the first and the last positions of the tree"},
    {"run": "histories above 512 records",
     "why": "the test store writes its whole image on every commit, so a run's time grows with the square",
     "instead": "`history-*` fits the growth per committed row"},
]
LIMITS = [
    {"limit": "One machine, with other work on it while the cases ran.",
     "why": "`cpu` and `elapsed` leave out the time other work held the processor, and `waiting_share` says how "
            "much that was. What the other work did to caches and clock frequency stays in the numbers. "
            "The quick check shows how another machine compares."},
    {"limit": "One drive: ext4 on LVM on dm-crypt on NVMe.",
     "why": "`blocked` on ext4 is mostly this drive's sync, and no other drive was at hand. The tmpfs cases "
            "show the same requests with no drive."},
    {"limit": "The Linux test store, not the [service on PostgreSQL](POSTGRES.md) and not a protected signer.",
     "why": "[LOCAL.md](LOCAL.md) keeps it to small tests. Its whole-image writes say nothing about another "
            "store, so the cost of a long history here is the test store's. Making it faster would tell a "
            "user nothing about the store they run."},
    {"limit": "No timing is checked in CI.",
     "why": "Times depend on the machine and the cases take from minutes to hours. `make -C security check` "
            "builds the benchmark, tests the fixture and checks these tables against the recorded cases."},
]
UNMEASURED = [
    {"cost": "any other processor", "use": "scale by the ratios `make -C security bench-quick` prints"},
    {"cost": "the [signing service on PostgreSQL 17](POSTGRES.md), a protected signer, or any store other "
             "than the test store",
     "use": "nothing here: the store's share of every time, and all history times and memory, are the test store's"},
    {"cost": "profiles with trees of height 16 or 20 other than `0x07` and `0x0b`",
     "use": "calculated: slots built x trees per slot x `units.tree_s` of that height"},
    {"cost": "histories above 512 records and the readers that hold them",
     "use": "calculated from the fits, for this test store only"},
    {"cost": "several signers or verifiers at once", "use": "nothing here"},
    {"cost": "documents above 1 MiB", "use": "the fit per kibibyte in `payload`"},
    {"cost": "moving a signature or a package", "use": "the byte counts in `layout` and `history`"},
    {"cost": "a cold file cache, and energy", "use": "nothing here"},
]


# The report's sentences and the three lists above stand on these cases.
CITED = ["unit", "sign-0x00.ext4", "sign-0x01.ext4", "sign-0x01.tmpfs", "sign-0x11.ext4", "sign-0x12.ext4",
         "sign-0x21.ext4", "sign-0x22.ext4", "sign-0x23.ext4", "sign-0x30.ext4", "far-0x11.ext4", "far-0x12.ext4",
         "far-0x21.ext4", "far-0x22.ext4", "far-0x23.ext4", "far-0x30.ext4", "history-0x01.ext4",
         "history-0x01.tmpfs", "history-0x22.ext4", "payload.ext4", "long-0x20.tmpfs", "tall-0x07-early.ext4",
         "tall-0x07-late.ext4", "tall-0x0b-early.ext4", "tall-0x0b-late.ext4"]


# ------------------------------------------------------------ statistics --

def stats(values, places=3):
    """Median always. A high quantile only when enough samples support it.
    No sample, no figure: the tables show a dash."""
    xs = sorted(values)
    n = len(xs)
    if not n:
        return {"n": 0, "min": None, "median": None, "max": None}
    out = {"n": n, "min": xs[0], "median": statistics.median(xs), "max": xs[-1]}
    if n >= P95:
        out["p95"] = xs[math.ceil(0.95 * n) - 1]
    if n >= P99:
        out["p99"] = xs[math.ceil(0.99 * n) - 1]
    return {k: v if k == "n" else round(v, places) for k, v in out.items()}


def series(record, name):
    """A series as it was recorded: wall, cpu, wait, and the doubts by place.
    A single sample is a series of one. A name ending in a dot is a block
    of its own (`create.`), whose parts carry no name."""
    parts = ("_ms", "_cpu_ms", "_wait_ms", "_doubt_ms")
    if name.endswith("."):
        wall, cpu, wait, doubt = (record[name[:-1]].get(part[1:]) for part in parts)
    else:
        wall, cpu, wait, doubt = (record.get(name + part) for part in parts)
    if not isinstance(wall, list):
        wall, cpu, wait, doubt = [wall], [cpu], [wait], {"0": doubt or 0}
    return wall, cpu, wait, doubt or {}


def sure(record, name, pick=None):
    """The places of a series, or of the picked ones, whose samples are not in doubt."""
    wall, _, _, doubt = series(record, name)
    return [i for i in (range(len(wall)) if pick is None else pick) if doubt.get(str(i), 0) <= DOUBT * wall[i]]


def samples(record, name, pick=None, scale=1.0):
    """The samples of a series that are not in doubt, as cpu, elapsed and blocked lists,
    and the share of their wall time spent waiting."""
    wall, cpu, wait, _ = series(record, name)
    index = sure(record, name, pick)
    if not index:
        raise SystemExit(f"every sample of `{name}` is in doubt: run its case again")
    return ([cpu[i] / scale for i in index], [(wall[i] - wait[i]) / scale for i in index],
            [max(0.0, wall[i] - wait[i] - cpu[i]) / scale for i in index],
            sum(wait[i] for i in index) / max(1e-9, sum(wall[i] for i in index)))


def timing(record, name, pick=None, scale=1.0):
    cpu, elapsed, blocked, share = samples(record, name, pick, scale)
    asked = len(series(record, name)[0]) if pick is None else len(pick)
    return {"cpu": stats(cpu), "elapsed": stats(elapsed), "blocked": stats(blocked),
            "waiting_share": round(share, 3), "left_out_in_doubt": asked - len(cpu)}


def elapsed_stats(values, scale):
    """Keep the recorded microseconds for the calculator's whole-ms limits."""
    return stats(values, places=6 if scale == 1000 else 3)


def each(pairs, scale=1000.0):
    """Statistics over single samples taken in several places, less those in doubt."""
    kept = [samples(record, name, None, scale) for record, name in pairs if sure(record, name)]
    if not kept:
        raise SystemExit(f"every sample of `{pairs[0][1]}` is in doubt: run its case again")
    return {"cpu": stats([x for cpu, _, _, _ in kept for x in cpu]),
            "elapsed": stats([x for _, elapsed, _, _ in kept for x in elapsed]),
            "left_out_in_doubt": len(pairs) - len(kept)}


def single(record, name, part=0, places=3):
    """A single sample's cpu (part 0) or elapsed (part 1) time, or None when it is in doubt."""
    return round(samples(record, name)[part][0], places) if sure(record, name) else None


def line(xs, ys, per):
    """Least squares: base_ms + per * x, the slope in microseconds."""
    slope, base = statistics.linear_regression(list(xs), list(ys))
    return {"base_ms": round(base, 3), per: round(slope * 1000, 3)}


def plane(points):
    """Least squares through the origin: z = a * x + c * y. Returns a, c and the largest miss."""
    sxx, sxy, syy = (sum(p[i] * p[j] for p in points) for i, j in ((0, 0), (0, 1), (1, 1)))
    sxz, syz = (sum(p[i] * p[2] for p in points) for i in (0, 1))
    det = sxx * syy - sxy * sxy
    a, c = (sxz * syy - syz * sxy) / det, (syz * sxx - sxz * sxy) / det
    return a, c, max(abs(a * x + c * y - z) for x, y, z in points)


SAME = ("cpu", "cpus", "memory_kib", "os", "kernel", "machine", "lean", "lake", "cc", "openssl", "python",
        "build", "commit", "binary_sha256")


def one_set(cases):
    """The cases are one machine, one commit and one build, with nothing uncommitted.
    A new run of some cases next to older records of the others would otherwise pass for one."""
    seen, loose = {}, []
    for name, by_store in cases.items():
        for store, record in by_store.items():
            env, label = record["environment"], name if store == "none" else f"{name}.{store}"
            seen.setdefault(json.dumps([env.get(key) for key in SAME], sort_keys=True), []).append(label)
            loose += [label] * bool(env.get("uncommitted"))
    if loose:
        sys.exit("measured with uncommitted changes to the reference or the driver: " + ", ".join(loose))
    if len(seen) > 1:
        sys.exit("the cases are not one set: machine, commit or binaries differ between "
                 + " | ".join(", ".join(group) for group in sorted(seen.values(), key=len)))


def load():
    """Every finished case, by name and by the filesystem of its store.
    A `.partial.json` is what a stopped run left behind and a `quick-` record a reduced one: not cases."""
    cases = {}
    for path in sorted(CASES.glob("*.json")):
        if not path.name.endswith(".partial.json") and not path.name.startswith("quick-"):
            name, _, store = path.name.removesuffix(".json").partition(".")
            cases.setdefault(name, {})[store or "none"] = json.loads(path.read_text())
    return cases


# ----------------------------------------------------------------- blocks --

def signing(profile, by_store, far):
    """One profile: its gapless run on each store, and its fixture run."""
    d, b, h, s, g = cylor.decode_profile(profile)
    records = list(by_store.values())
    keys = [entry for record in records for entry in record["keys"]]
    facts = records[0]["facts"]

    def process(name):
        return each([(e, name) for e in keys])

    def peak(path):
        return stats([path(e) for e in keys], 0)

    out = {
        "layout": layout(profile), "source": "measured on the normal paths",
        "root_generation_s": {**process("create."), "trees": g},
        "first_signature_s": {**process("first"), "trees": d * g, "signing_calls": facts["calls_for_first"]},
        "steady_ms": {}, "verify_ms": {}, "pauses": [],
        "memory_kib": {
            "key_generation_peak": peak(lambda e: e["create"]["peak_kib"]),
            "signer_started": peak(lambda e: e["opened"]["rss_kib"]),
            "signer_signing": peak(lambda e: e["after_first"]["rss_kib"]),
            "signer_peak_of_the_run": stats([record["keys"][0]["signer"]["peak_kib"] for record in records], 0),
            "verifier_peak": peak(lambda e: e["verifier"]["peak_kib"]),
            "tree_cache_payload_calculated": layout(profile)["tree_cache_payload_bytes"] // 1024},
        "signer_store_bytes": {"new_root": facts["store_bytes_created"], "signing": facts["store_bytes_after_first"],
                               "after_the_run": facts["run_store_bytes"], "per_signature": 0},
        "threads": facts["threads"]}
    again = [e for e in keys if "restart_ms" in e]
    if again:
        out["restart_s"] = {
            "source": "measured on the normal paths",
            "what": "first signature of a later process on a root in use: no slot is new",
            **each([(e, "restart") for e in again]), "trees": g, "signing_calls": facts["calls_for_restart"],
            "signer_resident_kib": stats([e["after_restart"]["rss_kib"] for e in again], 0)}
    ends = []
    for store, record in by_store.items():
        run = record["run"]
        ordinals = run["verified_ordinals"][1:]
        kinds = [event(o, profile) for o in ordinals]
        every = [i for i, kind in enumerate(kinds) if kind == "steady"]
        steady = sure(run, "sign", every)
        place = [ordinals[i] % b for i in steady]
        out["steady_ms"][store] = {
            **timing(run, "sign", every), "signatures": run["signatures"] + 1,
            "every_steady_signature": run["steady"],
            "early_cpu": stats([run["sign_cpu_ms"][i] for i, j in zip(steady, place) if j < b // 16]),
            "late_cpu": stats([run["sign_cpu_ms"][i] for i, j in zip(steady, place) if j >= b - b // 16]),
            "cpu_fit": {**line([(b - 1 - j) % 32 for j in place],
                               [run["sign_cpu_ms"][i] for i in steady], "per_link_us"),
                        "links": "(width - 1 - bottom position) % 32"},
            "resident_kib": {"first": run["resident"][0], "last": run["resident"][-1]}}
        for kind, trees in (("block-switch", 0), ("bottom-rollover", g), ("upper-rollover", 2 * g)):
            where = [i for i, k in enumerate(kinds) if k == kind]
            if where:
                scale = 1000 if trees else 1
                cpu, elapsed, _, _ = samples(run, "sign", where, scale)
                out["pauses"].append({
                    "event": kind, "source": "measured", "store": store, "trees_built": trees,
                    "ordinals": [ordinals[i] for i in where] if len(where) <= 8 else
                    f"{len(where)} from {ordinals[where[0]]:,} to {ordinals[where[-1]]:,}",
                    "unit": "s" if trees else "ms", "cpu": stats(cpu), "elapsed": elapsed_stats(elapsed, scale)})
        if "exhausted_ms" in run:
            out["exhausted_reply_ms"] = single(run, "exhausted")
        # Sample 0 is the first request of the verifying process and pays for what a process sets up once.
        # A sampled run keeps every `sample`-th ordinal and every rollover. Rollovers sit at the start of
        # a slot, where verification is cheapest, so only the evenly kept ordinals count here.
        sample = record["parameters"].get("sample", 1)
        even = [i for i in range(1, len(run["verify_ms"])) if ordinals[i - 1] % sample == 0]
        index = sure(run, "verify", even)
        links = [sum(x + 1 for x in digits(ordinals[i - 1], d, b)) for i in index]
        cpu = run["verify_cpu_ms"]
        out["verify_ms"][store] = {
            **{k: v for k, v in timing(run, "verify", even).items() if k != "blocked"},
            "early_cpu": stats([cpu[i] for i in index if ordinals[i - 1] % b < b // 16]),
            "late_cpu": stats([cpu[i] for i in index if ordinals[i - 1] % b >= b - b // 16]),
            "cpu_fit": {**line(links, [cpu[i] for i in index], "per_link_us"),
                        "links": "sum over the levels of digit + 1"},
            "isolated": {o: round(statistics.median(ns) / 1e6, 3) for o, ns in run["isolated_verify_ns"].items()}}
        if run["verified_ordinals"][-1] == b ** d - 1:
            # The run spent the root, so its last verification is at the last address. No fixture.
            ends += [cpu[i] for i in sure(run, "verify", [len(run["verify_ms"]) - 1])]
        if "published_vector" in record:
            out["published_vector"] = record["facts"]["published_vector"]
    if ends:
        out["verify_ms"]["last_address"] = {
            "source": "measured", "address": digits(b ** d - 1, d, b), "links": d * b, "cpu": stats(ends)}
    for store, record in (far or {}).items():
        for part in record["upper"]:
            for name, trees, ordinal in (("restart_rollover", 2 * g, part["ordinal"] - b),
                                         ("upper_rollover", (part["levels"] + 2) * g, part["ordinal"])):
                cpu, elapsed, _, _ = samples(part, name, None, 1000)
                out["pauses"].append({
                    "event": "bottom-rollover as the first request of a process" if name == "restart_rollover"
                    else f"upper-rollover of {part['levels']} level{'s'[:part['levels'] - 1]}, "
                         "the process started inside the upper slot",
                    "source": "fixture", "store": store, "trees_built": trees, "ordinals": [ordinal],
                    "unit": "s", "cpu": stats(cpu), "elapsed": elapsed_stats(elapsed, 1000),
                    "signing_calls": part["upper_rollover_calls"] if name == "upper_rollover" else 2})
        last = record["last"]
        index = range(1, len(last["verify_ms"]))
        out["verify_ms"]["last_address"] = {
            "source": "fixture", "address": record["facts"]["last"]["address"], "links": d * b,
            "cpu": timing(last, "verify", index)["cpu"],
            "isolated": round(statistics.median(last["isolated_verify_ns"]) / 1e6, 3)}
        out["restart_opening_slots_s"] = {
            "source": "fixture", "what": "first signature of a later process that has to open k slots first",
            "slots_opened": list(range(d)), "trees_built": [(k + 1) * g for k in range(d)],
            "cpu": [round(last["restart_cpu_ms"][i] / 1000, 3) if i in sure(last, "restart") else None
                    for i in reversed(range(len(last["restart_ms"])))]}
    return out


def tall(parts):
    """One whole tree of height 16 or 20, at its first and at its last positions."""
    out = {"layout": parts[0]["facts"]["layout"], "trees_built": 2 * len(parts),
           "source": "measured on the normal paths; the last positions after one forward jump"}
    for record in parts:
        create, signer, name = record["create"], record["signer"], record["facts"]["part"]
        part = out[name] = {"positions": record["facts"]["positions"]}
        rest, checks = range(1, len(record["sign_ms"])), range(1, len(record["verify_ms"]))
        part["sign_ms"], part["verify_ms"] = timing(record, "sign", rest), timing(record, "verify", checks)
        part["isolated_verify_ms"] = round(statistics.median(record["isolated_verify_ns"]) / 1e6, 3)
        if name == "late":
            end = sure(record, "verify", [len(record["verify_ms"]) - 1])
            part["last_address_verify_ms"] = record["verify_cpu_ms"][end[0]] if end else None
        part["memory_kib"] = {"signer_started": record["opened"]["rss_kib"],
                              "signer_signing": record["after_first"]["rss_kib"],
                              "signer_peak": signer["peak_kib"], "key_generation_peak": create["peak_kib"],
                              "verifier_peak": record["verifier"]["peak_kib"]}
        if "jump" in record:
            part["fixture"] = record["jump"]
            part["then"] = record["facts"]["end"]
    firsts = [{"first" + part: record["sign" + part][0] for part in ("_ms", "_cpu_ms", "_wait_ms")}
              | {"first_doubt_ms": record["sign_doubt_ms"].get("0", 0)} for record in parts]
    out["root_generation_s"] = {**each([(record, "create.") for record in parts]), "trees": 1}
    out["first_signature_s"] = {**each([(first, "first") for first in firsts]), "trees": 1}
    return out


def history(record):
    facts = record["facts"]
    n = facts["records"]
    rows = sure(record, "publish")
    cpu, elapsed, _, share = samples(record, "publish", rows)
    at = dict(zip(rows, zip(cpu, elapsed)))
    later = [row for row in rows if row]

    def near(values, row):
        """The median of the samples around a row. `values` maps a row to its sample."""
        window = [values[r] for r in range(max(1, row - 4), row + 5) if r in values]
        return round(statistics.median(window), 3) if window else None

    def one(values):
        assert len(values) == 1, values
        return values[0]

    out = {
        "source": "measured on the normal paths", "records": n, "document_bytes": facts["document_bytes"],
        "application_bytes": facts["application_bytes"], "signing_calls": facts["signing_calls"],
        "first_publication_s": round(at[0][0] / 1000, 3) if 0 in at else None,
        "publish_ms": {
            "by_committed_rows": {str(row): {"cpu": near(dict(zip(rows, cpu)), row),
                                             "elapsed": near(dict(zip(rows, elapsed)), row)}
                                  for row in sorted({1, n // 4, n // 2, n - 1})},
            "cpu_fit": line(later, [at[row][0] for row in later], "per_committed_row_us"),
            "elapsed_fit": line(later, [at[row][1] for row in later], "per_committed_row_us"),
            "waiting_share": round(share, 3), "left_out_in_doubt": n - len(rows)},
        "retry_ms": single(record, "retry"), "recover_ms": timing(record, "recover")["cpu"],
        "inspect_ms": timing(record, "inspect", range(1, len(record["inspect_ms"])))["cpu"],
        "bytes": {"package": facts["package_bytes"], "skip_entry": facts["skip_bytes"],
                  "publisher_new": facts["publisher_new_bytes"],
                  "publisher_fixed": facts["publisher_fixed_bytes"],
                  "publisher_per_record": one(facts["publisher_bytes_per_record"]),
                  "compact_reader": one(facts["compact_bytes"]),
                  "archive_reader_first_record": facts["archive_first_bytes"],
                  "archive_reader_per_record": one(facts["archive_bytes_per_record"])},
        "memory_kib": {"publisher_peak": record["publisher"]["peak_kib"],
                       "publisher_by_records": record["publisher_resident"],
                       "publisher_per_record": round(statistics.linear_regression(*zip(*record["publisher_resident"]))[0]),
                       "archive_reader_peak": record["archive"]["reader"]["peak_kib"],
                       "compact_reader_peak": record["compact"]["reader"]["peak_kib"]},
        "audit_ms": {}, "bridge": {}}
    for retention in ("compact", "archive"):
        part = record[retention]
        kept = sure(part, "receive")
        receive = samples(part, "receive", kept)
        out["audit_ms"][retention] = {
            "per_record": {"cpu": stats(receive[0]), "elapsed": stats(receive[1]),
                           "left_out_in_doubt": len(part["receive_ms"]) - len(kept)},
            "by_records": {str(row): {"cpu": near(dict(zip(kept, receive[0])), row),
                                      "elapsed": near(dict(zip(kept, receive[1])), row)}
                           for row in sorted({1, n // 2, n - 1})},
            # A sum over part of the history is not the history's: none when a record was left out.
            "whole_history_s": {"cpu": round(sum(receive[0]) / 1000, 3),
                                "elapsed": round(sum(receive[1]) / 1000, 3)}
            if len(kept) == len(part["receive_ms"]) else None,
            "reopen": {"cpu": single(part, "reopen"), "elapsed": single(part, "reopen", 1)},
            "records_kept": part["kept"], "reader_peak_kib": part["reader"]["peak_kib"]}
    gaps = sorted(map(int, record["bridge"]))
    for gap in gaps:
        part = record["bridge"][str(gap)]
        out["bridge"][str(gap)] = {"bytes": part["bridge_bytes"], "reader_ms": timing(part, "receive")["cpu"],
                                   "offline_compare_ms": timing(part, "compare")["cpu"]}
    out["bridge_cpu_fit"] = line(gaps, [out["bridge"][str(gap)]["reader_ms"]["median"] for gap in gaps],
                                 "per_skipped_record_us")
    return out


def payload(record):
    out = {"source": "measured on the normal paths", "profile": "0x01",
           "context_bytes": record["facts"]["context_bytes"], "sizes": {}}
    for size, part in record["sizes"].items():
        out["sizes"][size] = {"stopped": part["stopped"]} if "stopped" in part else {
            "sign": timing(part, "sign")["cpu"],
            "verify": timing(part, "verify", range(1, len(part["verify_ms"])))["cpu"],
            "signer_resident_kib": part["resident"]["rss_kib"]}
    sizes = [int(size) for size, part in out["sizes"].items() if "sign" in part]
    for name in ("sign", "verify"):
        slope, base = statistics.linear_regression(
            [size / 1024 for size in sizes], [out["sizes"][str(size)][name]["median"] for size in sizes])
        out[name + "_fit"] = {"base_ms": round(base, 3), "per_kibibyte_us": round(slope * 1000, 3)}
    return out


def isolated(record):
    out = {"source": "cylorBench: one process, no store, no session, no line protocol"}
    for name, value in record["isolated"].items():
        out[name] = value if name == "resident_kib" else {
            "unit": "ns per byte" if name.startswith("hex-") else "ns per operation",
            **stats([ns / value["per"] for ns in value["ns"]], 1)}
    return out


def built(cases):
    """Whole XMSS trees computed, by height. Each one hashed every leaf: no tree here is synthetic."""
    count = {}

    def trees(profile, slots):
        d, b, h, s, g = cylor.decode_profile(profile)
        count[h] = count.get(h, 0) + slots * g

    for name, by_store in cases.items():
        kind = name.split("-")[0]
        for record in by_store.values():
            if kind == "unit":
                count[10] = count.get(10, 0) + 2 * len(record["isolated"]["tree-root-h10"]["ns"]) + 1
                continue
            profile = record["parameters"].get("profile", 0x01)
            d = cylor.decode_profile(profile)[0]
            if kind in ("sign", "long"):
                trees(profile, (1 + d) * len(record["keys"]) + sum("restart_ms" in e for e in record["keys"])
                      + (1 + d if "published_vector" in record else 0))
                for _, what in record["run"]["events"]:
                    trees(profile, {"bottom-rollover": 1, "upper-rollover": 2}.get(what, 0))
            elif kind == "far":
                for part in record["upper"]:
                    k = part["levels"] + 1
                    trees(profile, 1 + d + sum(range(2, k + 1)) + k + 1)
                trees(profile, 1 + sum(range(1, d + 1)))
            elif kind == "tall":
                trees(profile, 2)
            else:
                trees(profile, 1 + d)
    return {f"height_{h}": n for h, n in sorted(count.items())}


def check_replay(run, facts, name):
    """Require the evidence as well as equality between schedules."""
    replay = run["facts"]
    events = {key for key in run["samples"] if key != "create" and not key.startswith("prepare_")}
    assert re.fullmatch("[0-9a-f]{128}", replay.get("transcript_sha512", "")), name
    assert replay.get("model_verified") == len(events), name
    for event in events:
        assert re.fullmatch("[0-9a-f]{128}", replay[event]["certificates_sha512"]), name
    assert replay == facts.setdefault(name, replay), f"{name} {run['mode']}: replay differs"
    return replay


def upper_rollovers(record):
    """One forward-only far fixture for each reachable upper rollover."""
    env = record["environment"]
    if env["uncommitted"]:
        raise SystemExit("uncommitted upper rollover experiment")
    cases, facts = {}, {}
    for run in record["runs"]:
        p, k, mode = run["profile"], run["levels"], run["mode"]
        d, w, _, _, g = cylor.decode_profile(p)
        assert (p, k) in UPPER and mode in MODES
        assert run["workers"] == (4 if "parallel" in mode else 1)
        name = f"0x{p:02x}"
        samples = run["samples"]
        events = {"create", "first", "restart_rollover", "upper_last", "upper"}
        events.update(f"level_{i}" for i in range(d - k, d - 2))
        if "ahead" in mode:
            events.add("prepare_upper")
        assert set(samples) == events
        evidence = check_replay(run, facts, (name, k))
        assert len(evidence["jumps"]) == k - 1
        assert evidence["first"]["calls_in_process"] == d
        assert evidence["restart_rollover"]["ordinal"] == w ** k - w
        assert evidence["restart_rollover"]["calls_in_process"] == 2
        assert evidence["upper_last"]["ordinal"] == w ** k - 1
        assert evidence["upper_last"]["certificates_sha512"] == evidence["restart_rollover"]["certificates_sha512"]
        assert evidence["upper"]["ordinal"] == w ** k
        assert evidence["upper"]["calls_in_process"] - evidence["upper_last"]["calls_in_process"] == k + 1
        assert samples["upper"]["cache_bytes"] == (d * g * 131072 if "disk" in mode else 0)
        case = cases.setdefault((name, k), {"profile": name, "upper_levels": k - 1, "ordinal": w ** k,
                                            "source": "fixture", "modes": {}})
        assert mode not in case["modes"]
        case["modes"][mode] = {
            "wall_ms": {key: samples[key]["wall_ms"] for key in ("restart_rollover", "prepare_upper", "upper")
                        if key in samples},
            "peak_kib": samples["upper"]["peak_kib"]}
    assert set(cases) == {(f"0x{p:02x}", k) for p, k in UPPER}
    assert all(set(case["modes"]) == set(MODES) for case in cases.values())
    return {"source": "fixture", "file": "bench/upper.json", "commit": env["commit"],
            "cpu": env["cpu"], "store": env["store"]["mount"], "cases": list(cases.values())}


def tree_options(record):
    """Keep the wall-time comparison separate from the single-core CPU series."""
    env = record["environment"]
    if env["uncommitted"]:
        raise SystemExit("uncommitted pause experiment")
    profiles = {}
    facts = {}
    for run in record["runs"]:
        code, mode = run["profile"], run["mode"]
        name = f"0x{code:02x}"
        d, w, height, _, g = cylor.decode_profile(code)
        assert code in PROFILES and mode in MODES and height == 10
        assert run["workers"] == (4 if "parallel" in mode else 1)
        samples = run["samples"]
        needed = {"create", "first", "restart"}
        if d > 1:
            needed.update(("bottom_last", "bottom"))
            if "ahead" in mode:
                needed.add("prepare_bottom")
        if code == 0x20:
            needed.update(("restart_rollover", "upper_last", "upper"))
            if "ahead" in mode:
                needed.add("prepare_upper")
        assert set(samples) == needed, (name, mode)
        replay = check_replay(run, facts, name)
        assert replay["first"]["calls_in_process"] == d
        assert replay["restart"]["calls_in_process"] == 1
        assert replay["restart"]["ordinal"] == (w if d > 1 else 0) + 1
        if d > 1:
            assert replay["bottom"]["ordinal"] == w
            assert replay["bottom"]["calls_in_process"] == d + w + 1
            assert replay["first"]["certificates_sha512"] == replay["bottom_last"]["certificates_sha512"]
            assert replay["bottom"]["certificates_sha512"] == replay["restart"]["certificates_sha512"]
        if code == 0x20:
            assert replay["upper"]["ordinal"] == w ** 2
            assert replay["upper"]["calls_in_process"] == 2 + w - 1 + 3
            assert replay["restart_rollover"]["certificates_sha512"] == replay["upper_last"]["certificates_sha512"]
        options = profiles.setdefault(name, {})
        assert mode not in options
        cache = max(s["cache_bytes"] for s in samples.values())
        assert cache == (d * g * 131072 if "disk" in mode else 0)
        result = {"source": "measured", "create_peak_kib": samples["create"]["peak_kib"],
                  "signer_peak_kib": max(s["peak_kib"] for key, s in samples.items() if key in
                                         ("first", "bottom_last", "bottom", "restart", "prepare_bottom")),
                  "cache_bytes": cache, "wall_ms": {}}
        for key, sample in samples.items():
            if key in ("restart_rollover", "upper", "prepare_upper", "upper_last"):
                fixture = result.setdefault("fixture", {"source": "fixture", "wall_ms": {}})
                if key != "upper_last":
                    fixture["wall_ms"][key] = sample["wall_ms"]
                fixture["peak_kib"] = max(fixture.get("peak_kib", 0), sample["peak_kib"])
            elif key != "bottom_last":
                result["wall_ms"][key] = sample["wall_ms"]
        options[mode] = result
    assert set(profiles) == {f"0x{p:02x}" for p in PROFILES}
    assert all(set(options) == set(MODES) for options in profiles.values())
    return {"source": "bench/pauses.json, one run per profile and mode",
            "commit": env["commit"], "cpu": env["cpu"], "store": env["store"]["mount"],
            "reference_modes": ["serial", "parallel"], "profiles": profiles}


def sizing_peaks(cases, profile):
    """Pool comparable observations without changing the benchmark's run medians.

    Every create uses the same command, even before history, payload or
    fixture work. For plain signing keep the 32-byte document workload.
    Count process peaks after jumps and restarts, but only time a normal
    first signature at ordinal zero.
    """
    setup, first, peaks = [], [], []
    for name, by_store in cases.items():
        for run in by_store.values():
            code = run["parameters"].get("profile", 0x01 if name == "payload" else None)
            if code != profile:
                continue
            if "create" in run:
                setup.append(single(run, "create.", 1))
            if "published_vector" in run:
                setup.append(single(run["published_vector"], "create.", 1))
            for key in run.get("keys", []):
                setup.append(single(key, "create.", 1))
                first.append(single(key, "first", 1))
                peaks.extend(key[process]["peak_kib"] for process in ("first_signer", "signer") if process in key)
            if name.startswith("far-"):
                setup.append(single(run["last"], "create.", 1))
                for part in run["upper"]:
                    setup.append(single(part, "create.", 1))
                    first.append(single(part, "first", 1))
                    peaks.append(part["signer"]["peak_kib"])
            if name.startswith("tall-"):
                peaks.append(run["signer"]["peak_kib"])
                if "jump" not in run and sure(run, "sign", [0]):
                    first.append(round(run["sign_ms"][0] - run["sign_wait_ms"][0], 3))

    def maximum(values):
        return max((v for v in values if v is not None), default=None)

    return {"source": "measured, including signer RSS after restarts and fixture jumps",
            "setup_ms": maximum(setup), "first_ms": maximum(first), "signer_kib": maximum(peaks)}


def checkpoints(lay, rebuild_ns):
    """One restart builds the bottom slot, a full path holds one cache per level."""
    points = lay["width"] // 32
    if len(rebuild_ns) != 5 or any(ns <= 0 for ns in rebuild_ns):
        sys.exit("expected five measurements of the checkpoint rebuild")
    return {
        "source": "calculated from the profile, except for the isolated rebuild time",
        "stride": 32, "max_links_per_lookup": 31, "points_per_slot": points,
        "bytes_per_slot": points * 64, "full_path_bytes": points * 64 * lay["depth"],
        "rebuild_bottom_ms": {
            "source": "measured in isolation, from tail derivation through the endpoint, excluding XMSS",
            **stats([ns / 1e6 for ns in rebuild_ns])}}


def summary(cases):
    profiles, talls, histories = {}, {}, {}
    for name, by_store in cases.items():
        kind, _, rest = name.partition("-")
        if kind in ("sign", "long"):
            profile = int(rest, 16)
            profiles[f"0x{profile:02x}"] = signing(profile, by_store, cases.get(f"far-0x{profile:02x}"))
        elif kind == "history":
            histories[rest] = {store: history(record) for store, record in by_store.items()}
    for profile in sorted({name.split("-")[1] for name in cases if name.startswith("tall-")}):
        talls[profile] = tall([record for name, by_store in cases.items() if name.startswith(f"tall-{profile}")
                               for record in by_store.values()])
    rebuild = cases["unit"]["none"].get("checkpoint_rebuild_ns", {})
    if set(rebuild) != set(profiles) | set(talls):
        sys.exit("expected one checkpoint rebuild series for each signing profile")
    for name, row in (profiles | talls).items():
        row["sizing_peaks"] = sizing_peaks(cases, int(name, 16))
        row["checkpoints"] = checkpoints(row["layout"], rebuild[name])
    env = next(iter(cases["unit"].values()))["environment"]
    iso = isolated(cases["unit"]["none"])
    # What a signer holds above its start: every level on its path, and every tree it has cached.
    # A process that made a root's first signature has every level's trees, a restarted one the bottom slot's.
    held = []
    for p in profiles.values():
        d, g, started = p["layout"]["depth"], p["layout"]["trees_per_slot"], p["memory_kib"]["signer_started"]["median"]
        held.append((d, d * g, p["memory_kib"]["signer_signing"]["median"] - started))
        if "restart_s" in p:
            held.append((d, g, p["restart_s"]["signer_resident_kib"]["median"] - started))
    per_level, per_tree, miss = plane(held)
    units = {
        "source": "medians measured here, for the calculations of the sizing guide",
        "link_us": round(iso["link"]["median"] / 1000, 3), "leaf_ms": round(iso["leaf"]["median"] / 1e6, 3),
        "xmss_sign_ms": round(iso["xmss-sign-h10"]["median"] / 1e6, 3),
        "xmss_verify_ms": round(iso["xmss-verify-h10"]["median"] / 1e6, 3),
        "tree_s": {"10": round(statistics.median(
            p["root_generation_s"]["cpu"]["median"] / p["root_generation_s"]["trees"] for p in profiles.values()), 3),
            **{str(t["layout"]["height"]): t["root_generation_s"]["cpu"]["median"] for t in talls.values()}},
        "resident_started_kib": statistics.median(
            p["memory_kib"]["signer_started"]["median"] for p in profiles.values()),
        "resident_fit": "started + per level * depth + per cached tree * trees, least squares over "
                        f"{len(held)} processes of height-10 profiles, largest miss {round(miss)} KiB",
        "resident_per_level_kib": round(per_level),
        "resident_per_cached_tree_kib": {
            "10": round(per_tree),
            **{str(t["layout"]["height"]): round(t["early"]["memory_kib"]["signer_signing"]
               - t["early"]["memory_kib"]["signer_started"] - per_level) for t in talls.values() if "early" in t}},
        "blocked_ms": {
            "what": "per signature, off the processor: the store's write and sync, the pipe, the driver's read",
            **{store: statistics.median(p["steady_ms"][store]["blocked"]["median"]
                                        for p in profiles.values() if store in p["steady_ms"])
               for store in sorted({s for p in profiles.values() for s in p["steady_ms"]})}}}
    for p in profiles.values():
        g, d, tree = p["layout"]["trees_per_slot"], p["layout"]["depth"], units["tree_s"]["10"]
        p["calculated"] = {"source": "calculated: trees built times units.tree_s",
                           "root_generation_s": round(g * tree, 3), "first_signature_s": round(d * g * tree, 3),
                           # A root of one level has no slot to replace: it is spent when its slot is.
                           **({"bottom_rollover_s": round(g * tree, 3)} if d > 1 else {})}
    return {
        "about": {"made_by": "security/model/bench_report.py from cases/, pauses.json, upper.json and tall/ in security/bench",
                  "tree_options": "separate wall-time comparisons. See bench/pauses.json, bench/upper.json and bench/tall/",
                  "cpu": "processor time of the reference process",
                  "elapsed": "request to reply, less the time the process or the driver was ready and had no "
                             "processor",
                  "blocked": "the part of elapsed that is not cpu: the store's write and sync, the pipe, and the "
                             "driver reading the reply",
                  "quantiles": f"p95 from {P95} samples, p99 from {P99}",
                  "source": "every block says measured, fixture or calculated",
                  "cache_state": "each process builds trees and stride-32 checkpoints on first use of a slot. "
                                 "The file cache is warm. Every path is real."},
        "machine": {key: env[key] for key in (
            "cpu", "cpus", "performance_cpus", "efficiency_cpus", "governor", "memory_kib", "os", "kernel",
            "machine", "lean", "lake", "cc", "openssl", "python", "build", "workers", "payload")},
        "runs": [{"case": name, "store": store, "mount": record["environment"]["store"]["mount"],
                  "date": record["environment"]["date"], "seconds": record["seconds"],
                  "commit": record["environment"]["commit"], "uncommitted": record["environment"]["uncommitted"],
                  "binary_sha256": record["environment"]["binary_sha256"],
                  "pinned_cpu": record["environment"]["pinned_cpu"],
                  "load_average": record["environment"]["load_average"].split()[0]}
                 for name, by_store in cases.items() for store, record in by_store.items()],
        "isolated": iso, "units": units, "profiles": dict(sorted(profiles.items())), "tall": talls,
        "history": histories, "payload": payload(next(iter(cases["payload"].values()))),
        "tree_options": {**tree_options(json.loads((DATA / "pauses.json").read_text())),
                         "tall": bench_tall.check(bench_tall.read(DATA / "tall")),
                         "upper_rollovers": upper_rollovers(json.loads((DATA / "upper.json").read_text()))},
        "trees_built": built(cases), "skipped": SKIPPED, "limits": LIMITS, "unmeasured": UNMEASURED}


# ----------------------------------------------------------------- tables --

def three(s):
    """median / p95 / p99, a dash where the sample count does not support it."""
    return " / ".join(num(s.get(key)) for key in ("median", "p95", "p99"))


def spread(s):
    return num(s["median"]) if s["n"] <= 1 else f"{num(s['median'])} ({num(s['min'])} to {num(s['max'])})"


def unit(ns):
    return (f"{ns:,.0f} ns" if ns < 1e4 else f"{ns / 1e3:,.1f} us" if ns < 1e6 else
            f"{ns / 1e6:,.2f} ms" if ns < 1e9 else f"{ns / 1e9:,.2f} s")


def mib(kib):
    return num(kib / 1024)


def shape(lay):
    return f"{lay['depth']} x {lay['width']:,}", f"2^{lay['capacity_log2']}"


def tables(data):
    out = {}
    profiles = data["profiles"]

    def main(p):
        return p["steady_ms"].get("ext4") or next(iter(p["steady_ms"].values()))

    def seen(p):
        return p["verify_ms"].get("ext4") or next(v for k, v in p["verify_ms"].items() if k != "last_address")

    def last(p, source=True):
        end = p["verify_ms"].get("last_address")
        return "-" if not end else num(end["cpu"]["median"]) + f", {end['source']}" * source

    options = data["tree_options"]["profiles"]

    def pause(row, name):
        ms = row["wall_ms"].get(name)
        return "-" if ms is None else unit(ms * 1e6)

    out["tree-options"] = table(
        ["Mode", "Create", "First", "Restart", "Prepare bottom", "Bottom", "Peak MiB, create / sign", "Cache KiB"],
        [[mode, *(pause(row, key) for key in ("create", "first", "restart", "prepare_bottom", "bottom")),
          mib(row["create_peak_kib"]) + " / " + mib(row["signer_peak_kib"]), row["cache_bytes"] // 1024]
         for mode, row in options["0x23"].items()])
    out["tree-upper"] = table(
        ["Mode", "Cold bottom rollover", "Prepare upper", "Upper rollover", "Peak MiB"],
        [[mode, *(pause(row["fixture"], k) for k in ("restart_rollover", "prepare_upper", "upper")),
          mib(row["fixture"]["peak_kib"])] for mode, row in options["0x20"].items()])

    def pair(rows, event):
        return " / ".join(pause(rows[m], event) for m in ("serial", "parallel"))

    out["tree-far"] = table(
        ["Profile", "Ordinal", "Upper levels replaced", "Cold bottom", "Upper", "Peak signer MiB"],
        [[f"`{c['profile']}`", f"{c['ordinal']:,}", c["upper_levels"], pair(c["modes"], "restart_rollover"),
          pair(c["modes"], "upper"), " / ".join(mib(c["modes"][m]["peak_kib"]) for m in ("serial", "parallel"))]
         for c in data["tree_options"]["upper_rollovers"]["cases"]])

    out["tree-parallel"] = table(
        ["Profile", "Create", "First", "Restart", "Bottom", "Peak signer MiB"],
        [[f"`{name}`", *(pair(rows, key) for key in ("create", "first", "restart", "bottom")),
          " / ".join(mib(rows[m]["signer_peak_kib"]) for m in ("serial", "parallel"))]
         for name, rows in options.items()])

    tall_rows = []
    for name, modes in data["tree_options"]["tall"]["profiles"].items():
        for event in ("create", "first", "restart"):
            one, four = modes["serial"][event], modes["parallel"][event]
            tall_rows.append([f"`{name}`", event,
                              *(" / ".join(f"{s[k] / 1000:,.1f}" for s in (one, four))
                                for k in ("wall_ms", "cpu_ms")),
                              " / ".join(f"{s['peak_kib'] / 1024:.1f}" for s in (one, four)),
                              f"{one['wall_ms'] / four['wall_ms']:.2f}×"])
    out["tree-tall"] = table(
        ["Profile", "Operation", "Elapsed (s)", "Process CPU (s)", "Peak RSS (MiB)", "Elapsed speedup"],
        tall_rows)

    out["profiles"] = table(
        ["Profile", "Depth x width", "Capacity", "Root generation (s)", "First signature (s)", "Restart (s)",
         "Steady signature (ms): median / p95 / p99", "Steady samples", "Verification (ms): early / late",
         "Verification at the last address (ms), source", "Signatures in the run"],
        [[f"`{name}`", *shape(p["layout"]), num(p["root_generation_s"]["cpu"]["median"]),
          num(p["first_signature_s"]["cpu"]["median"]),
          num(p.get("restart_s", {}).get("cpu", {}).get("median")), three(main(p)["cpu"]),
          f"{main(p)['cpu']['n']:,}",
          " / ".join([num(seen(p)["early_cpu"]["median"]), num(seen(p)["late_cpu"]["median"])]), last(p),
          f"{main(p)['signatures']:,}"] for name, p in profiles.items()])

    out["store"] = table(
        ["Profile", "Store", "Request to reply (ms): median / p95 / p99", "Of it, off the processor (ms)",
         "Processor (ms)", "Wall time lost to other work"],
        [[f"`{name}`", store, three(part["elapsed"]), three(part["blocked"]), num(part["cpu"]["median"]),
          f"{part['waiting_share']:.0%}"] for name, p in profiles.items() for store, part in p["steady_ms"].items()])

    out["pauses"] = table(
        ["Profile", "Request", "Ordinal", "Source", "Trees built", "Samples", "Processor: median (range)",
         "p95 / p99", "Unit"],
        [[f"`{name}`", e["event"], ", ".join(f"{o:,}" for o in e["ordinals"]) if isinstance(e["ordinals"], list)
          else e["ordinals"], f"{e['source']}, {e['store']}", e["trees_built"], e["cpu"]["n"], spread(e["cpu"]),
          f"{num(e['cpu'].get('p95'))} / {num(e['cpu'].get('p99'))}", e["unit"]]
         for name, p in profiles.items() for e in p["pauses"]])

    def restarts(name, p):
        if "restart_s" in p:
            yield [f"`{name}`", 0, "measured", p["restart_s"]["trees"], spread(p["restart_s"]["cpu"])]
        far = p.get("restart_opening_slots_s", {})
        for k, trees, cpu in zip(*(far.get(key, ()) for key in ("slots_opened", "trees_built", "cpu"))):
            if cpu is not None:
                yield [f"`{name}`", k, "fixture", trees, num(cpu)]

    out["restart"] = table(
        ["Profile", "Slots the request opens", "Source", "Trees built", "First signature of the process (s)"],
        [row for name, p in profiles.items() for row in restarts(name, p)])

    out["checkpoints"] = table(
        ["Profile", "Width", "Points per slot", "Digest bytes per slot", "Digest bytes on the full path",
         "Rebuild bottom chain alone (ms), median and range"],
        [[f"`{name}`", f"{row['layout']['width']:,}", f"{c['points_per_slot']:,}", f"{c['bytes_per_slot']:,}",
          f"{c['full_path_bytes']:,}", spread(c["rebuild_bottom_ms"])]
         for name, row in sorted((profiles | data["tall"]).items(), key=lambda item: item[1]["layout"]["width"])
         for c in [row["checkpoints"]]])

    out["state"] = table(
        ["Profile", "Signature (bytes)", "Signer store: new / signing (bytes)",
         "Signer resident: started / new root / restarted / peak of the run (MiB)",
         "Tree cache payload, calculated (MiB)",
         "Key generation peak (MiB)", "Verifier peak (MiB)"],
        [[f"`{name}`", f"{p['layout']['signature_bytes']:,}",
          f"{p['signer_store_bytes']['new_root']:,} / {p['signer_store_bytes']['signing']:,}",
          " / ".join(mib(block["median"]) if block else "-" for block in (
              p["memory_kib"]["signer_started"], p["memory_kib"]["signer_signing"],
              p.get("restart_s", {}).get("signer_resident_kib"), p["memory_kib"]["signer_peak_of_the_run"])),
          mib(p["memory_kib"]["tree_cache_payload_calculated"]), mib(p["memory_kib"]["key_generation_peak"]["median"]),
          mib(p["memory_kib"]["verifier_peak"]["median"])] for name, p in profiles.items()])

    out["tall"] = table(
        ["Profile", "Tree height", "Root generation (s)", "First signature (s)", "Positions", "Source", "Samples",
         "Signature (ms): median / p95 / p99", "Verification (ms): median / p95 / p99",
         "Signer resident: started / signing (MiB)"],
        [[f"`{name}`", t["layout"]["height"], num(t["root_generation_s"]["cpu"]["median"]),
          num(t["first_signature_s"]["cpu"]["median"]), f"{t[part]['positions'][0]:,} to {t[part]['positions'][1]:,}",
          "fixture" if "fixture" in t[part] else "measured", t[part]["sign_ms"]["cpu"]["n"],
          three(t[part]["sign_ms"]["cpu"]), three(t[part]["verify_ms"]["cpu"]),
          f"{mib(t[part]['memory_kib']['signer_started'])} / {mib(t[part]['memory_kib']['signer_signing'])}"]
         for name, t in data["tall"].items() for part in ("early", "late") if part in t])

    def equal(name):
        if name in profiles:
            p, lay = profiles[name], profiles[name]["layout"]
            bottom = [e for e in p["pauses"] if e["event"] == "bottom-rollover"]
            return [f"`{name}`", *shape(lay), f"{lay['signature_bytes']:,}", f"{p['signer_store_bytes']['signing']:,}",
                    num(p["root_generation_s"]["cpu"]["median"]), num(p["first_signature_s"]["cpu"]["median"]),
                    f"{num(main(p)['early_cpu']['median'])} to {num(main(p)['late_cpu']['median'])}", last(p, False),
                    f"{num(bottom[0]['cpu']['median'])} every {lay['width']:,}" if bottom else "-",
                    mib(p["memory_kib"]["signer_signing"]["median"])]
        t = data["tall"][name]
        lay = t["layout"]
        sign = {part: t[part]["sign_ms"]["cpu"]["median"] for part in ("early", "late")}
        return [f"`{name}`", *shape(lay), f"{lay['signature_bytes']:,}", f"{lay['signer_store_bytes']:,}",
                num(t["root_generation_s"]["cpu"]["median"]), num(t["first_signature_s"]["cpu"]["median"]),
                f"{num(sign['early'])} to {num(sign['late'])}", num(t["late"]["last_address_verify_ms"]), "none",
                mib(t["early"]["memory_kib"]["signer_signing"])]

    pairs = [pair for pair in (("0x11", "0x0b"), ("0x23", "0x30"))
             if all(name in profiles or {"early", "late"} <= set(data["tall"].get(name, ())) for name in pair)]
    out["equal"] = table(
        ["Profile", "Depth x width", "Capacity", "Signature (bytes)", "Signer store (bytes)", "Root generation (s)",
         "First signature of a process (s)", "Steady signature, first to last positions (ms)",
         "Verification at the last address, fixture (ms)", "Bottom rollover (s)", "Signer resident (MiB)"],
        [equal(name) for pair in pairs for name in pair])

    histories = [(name, store, h) for name, by_store in data["history"].items() for store, h in by_store.items()]
    out["history"] = table(
        ["Profile", "Store", "Records", "Publication by rows already committed (ms)", "Growth per row (ms)",
         "Full audit per record, compact (ms): median / p95 / p99",
         "Full audit per record, archive: first / middle / last (ms)", "Reopen: compact / archive (ms)"],
        [[f"`{name}`", store, h["records"],
          ", ".join(f"{row}: {num(v['elapsed'])}" for row, v in h["publish_ms"]["by_committed_rows"].items()),
          num(h["publish_ms"]["elapsed_fit"]["per_committed_row_us"] / 1000),
          three(h["audit_ms"]["compact"]["per_record"]["elapsed"]),
          " / ".join(num(v["elapsed"]) for v in h["audit_ms"]["archive"]["by_records"].values()),
          " / ".join(num(h["audit_ms"][r]["reopen"]["elapsed"]) for r in ("compact", "archive"))]
         for name, store, h in histories])

    first = {name: next(iter(by_store.values())) for name, by_store in data["history"].items()}
    out["history-bytes"] = table(
        ["Profile", "Package", "Skip entry", "Publisher: new, then fixed + per record", "Compact reader, any length",
         "Archive reader: first record + per record"],
        [[f"`{name}`", f"{h['bytes']['package']:,}", h["bytes"]["skip_entry"],
          f"{h['bytes']['publisher_new']:,}, then {h['bytes']['publisher_fixed']:,} + "
          f"{h['bytes']['publisher_per_record']:,}",
          f"{h['bytes']['compact_reader']:,}",
          f"{h['bytes']['archive_reader_first_record']:,} + {h['bytes']['archive_reader_per_record']:,}"]
         for name, h in first.items()])

    out["history-memory"] = table(
        ["Profile", "Records", "Publisher resident by records (MiB)", "Growth per record (MiB)",
         "Peak: publisher / archive reader / compact reader (MiB)"],
        [[f"`{name}`", h["records"],
          ", ".join(f"{n:,}: {mib(k)}" for n, k in h["memory_kib"]["publisher_by_records"]
                    if n in (1, h["records"] // 4, h["records"] // 2, h["records"])),
          f"{h['memory_kib']['publisher_per_record'] / 1024:.2f}",
          " / ".join(mib(h["memory_kib"][key]) for key in ("publisher_peak", "archive_reader_peak",
                                                           "compact_reader_peak"))]
         for name, h in first.items()])

    out["bridges"] = table(
        ["Profile", "Records skipped", "Bridge (bytes)", "Reader accepts (ms)", "Offline comparison (ms)"],
        [[f"`{name}`", gap, f"{part['bytes']:,}", spread(part["reader_ms"]), spread(part["offline_compare_ms"])]
         for name, h in first.items() for gap, part in h["bridge"].items()])

    out["isolated"] = table(
        ["Series", "One", "Samples", "Median", "Range"],
        [[f"`{name}`", v["unit"].removeprefix("ns per "), v["n"], unit(v["median"]),
          f"{unit(v['min'])} to {unit(v['max'])}"]
         for name, v in data["isolated"].items() if isinstance(v, dict) and "median" in v])

    out["payload"] = table(
        ["Document (bytes)", "Signature (ms)", "Verification (ms)", "Signer resident (MiB)"],
        [[f"{int(size):,}", spread(part["sign"]), spread(part["verify"]), mib(part["signer_resident_kib"])]
         if "sign" in part else [f"{int(size):,}", "stopped", "-", "-"]
         for size, part in data["payload"]["sizes"].items()])

    out["runs"] = table(
        ["Case", "Store", "Started (UTC)", "Minutes", "Commit", "Load average"],
        [[f"`{r['case']}`", r["store"], r["date"][:16].replace("T", " "), num(r["seconds"] / 60),
          f"`{r['commit'][:7]}`" + (" + changes" if r["uncommitted"] else ""), r["load_average"]]
         for r in data["runs"]])

    units, machine = data["units"], data["machine"]
    heights = ", ".join(f"height {h}: {num(seconds)} s" for h, seconds in units["tree_s"].items())
    cached = ", ".join(f"height {h}: {mib(k)} MiB" for h, k in units["resident_per_cached_tree_kib"].items())
    out["units"] = table(["Unit", "Median on this machine"], [
        ["One disclosure link", f"{num(units['link_us'])} us"],
        ["One XMSS leaf", f"{num(units['leaf_ms'])} ms"],
        ["One whole tree", heights],
        ["One XMSS signature, one XMSS verification, height 10",
         f"{num(units['xmss_sign_ms'])} ms, {num(units['xmss_verify_ms'])} ms"],
        ["Signer process before its first signature", f"{mib(units['resident_started_kib'])} MiB"],
        ["Each level of the signer's path", f"{mib(units['resident_per_level_kib'])} MiB"],
        ["Each tree the signer has cached", cached],
        ["Off the processor for one signature: the store's write and sync, and the pipe",
         ", ".join(f"{store}: {num(ms)} ms" for store, ms in units["blocked_ms"].items() if store != "what")]])
    out["machine"] = table(["", "Recorded with every case"], [
        ["Processor", f"{machine['cpu']}, {machine['cpus']} CPUs: performance cores {machine['performance_cpus']}, "
                      f"efficiency cores {machine['efficiency_cpus']}, governor `{machine['governor']}`"],
        ["Memory", f"{machine['memory_kib'] / 2 ** 20:.0f} GiB"],
        ["System", f"{machine['os']}, Linux {machine['kernel']}, {machine['machine']}"],
        ["Toolchain", f"{machine['lean']}; {machine['lake']}; {machine['cc']}; {machine['openssl'].split(' (')[0]}; "
                      f"Python {machine['python']}"],
        ["Build mode", machine["build"]],
        ["Workers", machine["workers"]],
        ["Payload", f"context {machine['payload']['context_bytes']} bytes, document "
                    f"{machine['payload']['document_bytes']} bytes, unless the table says otherwise"],
        ["Cache state", data["about"]["cache_state"]]])

    out["built"] = table(["Tree height", "Whole trees built"],
                         [[key.removeprefix("height_"), f"{n:,}"] for key, n in data["trees_built"].items()])
    out["skipped"] = table(["Not run", "Why", "What stands in"],
                           [[x["run"], x["why"], x["instead"]] for x in data["skipped"]])
    out["limits"] = table(["Limit", "Why it stands"], [[x["limit"], x["why"]] for x in data["limits"]])
    out["unmeasured"] = table(["Cost not measured", "What the sizing guide can use"],
                              [[x["cost"], x["use"]] for x in data["unmeasured"]])
    return out


BLOCK = re.compile(r"(<!-- table ([\w-]+) -->\n).*?(<!-- end -->)", re.S)


def main():
    missing = [name for name in CITED if not (CASES / f"{name}.json").exists()]
    if missing:
        sys.exit(f"the report cites cases that {CASES.relative_to(SECURITY.parent)} does not hold: "
                 + ", ".join(missing))
    cases = load()
    one_set(cases)
    data = json.loads(json.dumps(summary(cases)))
    text = compact_json(data) + "\n"
    made = tables(data)
    used = set()

    def fill(match):
        used.add(match.group(2))
        return match.group(1) + made[match.group(2)] + "\n" + match.group(3)

    report = BLOCK.sub(fill, REPORT.read_text())
    assert used == set(made), f"tables without a place in the report: {sorted(set(made) - used)}"
    if "--check" in sys.argv:
        stale = [path.name for path, new in ((SUMMARY, text), (REPORT, report)) if path.read_text() != new]
        print("out of date: " + ", ".join(stale) if stale else "summary and tables match the cases")
        sys.exit(1 if stale else 0)
    SUMMARY.write_text(text)
    REPORT.write_text(report)
    print("wrote", SUMMARY.relative_to(SECURITY.parent), "and the tables of", REPORT.relative_to(SECURITY.parent))


if __name__ == "__main__":
    main()
