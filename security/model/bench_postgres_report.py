"""Summarize the separate PostgreSQL cases and regenerate POSTGRES-BENCHMARK.md."""
from collections import defaultdict
import json
from statistics import median
import sys

import bench_archives as archives
import bench_audit
import bench_postgres as driver
import bench_postgres_trees as trees
import bench_report as base
import cylor
from bench_reference import DOUBT, compact_json, event, layout
from bench_report import mib, stats, sure, three
from bench_tables import DATA, SECURITY, check_service_batches, num, table

ROOT = DATA / "postgres"
REPORT = SECURITY / "POSTGRES-BENCHMARK.md"
SUMMARY = ROOT / "summary.json"
EXTRA = ROOT / "sizing"
SKIPPED = [
    {"run": "Bottom rollover on 0x01", "why": "One slot. The next request returns exhausted."},
    {"run": "Higher rollovers and exhaustion of deeper profiles",
     "why": "Gapless runs cover three bottom rollovers. Even 0x21 needs 1,048,576 signatures before its first upper rollover."},
    {"run": "Other profiles and histories beyond the recorded lengths",
     "why": "The two batches cover all six recommended defaults and histories of 1,024 to 4,096 records."},
    {"run": "Long runs in CI", "why": "They take minutes per case and depend on the host and drive."},
]
UNMEASURED = [
    {"cost": "Other processors, drives, databases and concurrent client workloads",
     "use": "Repeat on the intended host. The timings are for one client per root."},
    {"cost": "Background CPU, transient connections at startup and uniquely resident database memory",
     "use": "Elapsed includes server work. Individual process peaks can share pages."},
    {"cost": "Reopening a compact reader in isolation",
     "use": "Full audits keep a reader open. Use the switch timing only when replacing an archive."},
    {"cost": "Long-run space after vacuum, retention of WAL and backups, and storage for other document sizes",
     "use": "Use the measured file deltas for these runs only. Provision for churn separately."},
    {"cost": "Cold caches, replication and failover", "use": "No estimate."},
]


def timings(part, name, pick=None, scale=1):
    """The same accepted indices for service CPU, backend CPU and latency."""
    wall = part[name + "_ms"]
    indices = range(len(wall)) if pick is None else pick
    kept = sure(part, name, indices)
    fields = {"cpu": part[name + "_cpu_ms"], "wall": wall, "wait": part[name + "_wait_ms"]}
    if name + "_backend_cpu_ms" in part:
        fields["backend_cpu"] = part[name + "_backend_cpu_ms"]
        fields["backend_wait"] = part[name + "_backend_wait_ms"]
    fields["elapsed"] = [w - q for w, q in zip(wall, fields["wait"])]
    fields["blocked"] = [max(0, e - c) for e, c in zip(fields["elapsed"], fields["cpu"])]
    return {**{key: stats([values[i] / scale for i in kept], places=6 if key == "elapsed" and scale == 1000 else 3)
               for key, values in fields.items()},
            "left_out_in_doubt": len(indices) - len(kept),
            "waiting_share": round(sum(fields["wait"][i] for i in kept) / sum(wall[i] for i in kept), 4)
            if kept else None}


def restart(steps):
    """Pair startup, recovery and signing on the same key, including only complete triples."""
    kept = set.intersection(*(set(sure(part, name)) for part, name in steps))
    totals = [sum(part[name + "_ms"][i] - part[name + "_wait_ms"][i] for part, name in steps)
              for i in kept]
    return stats([t / 1000 for t in totals], places=6)


def memory(*parts):
    peak = {}
    for part in parts:
        for point in part["snapshots"].values():
            for key, values in {"service": point["service"], **point["postgres"]}.items():
                peak[key] = max(peak.get(key, 0), values["peak_kib"])
    return peak


def growth(part, n, start=0):
    """Finite differences of allocated bytes. Preserve decreases and WAL separately."""
    points = part["snapshots"]
    a, b = (points[str(k)]["bytes"] for k in (start, n))
    return {"from": start, "to": n, "database_start": a["database"], "database_end": b["database"],
            "database_per_item": round((b["database"] - a["database"]) / (n - start), 2),
            "wal_per_item": round((b["wal_position"] - a["wal_position"]) / (n - start), 2),
            "relation_growth": {name: value - a["relations"][name] for name, value in b["relations"].items()
                                if value != a["relations"][name]}}


def signing(r, store):
    f, run = r["facts"], r["run"]
    events = dict(f["run_events"])
    n = f["run_signatures"]
    steady = [o - 1 for o in range(1, n) if o not in events]
    pauses = []
    for name in sorted(set(events.values())):
        ordinals = [o for o, kind in events.items() if kind == name]
        switch = name == "block-switch"
        pauses.append({"event": name, "source": "measured", "store": store, "ordinals": ordinals,
                       "unit": "ms" if switch else "s",
                       **timings(run, "sign", [o - 1 for o in ordinals], 1 if switch else 1000)})
    return {"source": "measured", "layout": f["layout"],
            "root_generation_s": timings(r, "create", scale=1000),
            "first_signature_s": timings(r, "first", scale=1000),
            "serve_s": timings(r, "serve", scale=1000), "recover_ms": timings(r, "recover"),
            "restart_s": timings(r, "restart", scale=1000),
            "restart_through_reply_s": restart([(r, k) for k in ("serve", "recover", "restart")]),
            "steady_ms": {store: {**timings(run, "sign", steady), "signatures": n}},
            "verify_ms": {store: timings(r["offline"][0], "verify", range(1, n))},
            "pauses": pauses, "memory_kib": memory(run, r),
            "database_bytes": {"empty": r["empty_bytes"]["database"],
                               "root": run["snapshots"]["0"]["bytes"]["database"],
                               "certificates": run["snapshots"]["1"]["bytes"]["certificates"],
                               **growth(run, n, 1)}}


def history_series(part, name, n, rows):
    kept = sure(part, name, rows)
    wall, cpu, wait, _ = base.series(part, name)
    elapsed = [w - q for w, q in zip(wall, wait)]
    by_length = {}
    for key, point in part["snapshots"].items():
        if not key.isdecimal() or not int(key):
            continue
        k = int(key)
        window = [i for i in kept if max(0, k - 64) <= i < k]
        by_length[key] = {"elapsed": stats([elapsed[i] for i in window])["median"],
                          "service_kib": point["service"]["rss_kib"],
                          "backend_kib": point["postgres"]["backend"]["rss_kib"]}
    if len(kept) < 2:
        sys.exit(f"too few usable {name} samples to fit growth")
    return {"per_record": timings(part, name, rows), "by_records": by_length,
            "cpu_fit": base.line(kept, [cpu[i] for i in kept], "per_committed_row_us"),
            "elapsed_fit": base.line(kept, [elapsed[i] for i in kept], "per_committed_row_us"),
            "whole_history_s": {"cpu": round(sum(cpu) / 1000, 3), "elapsed": round(sum(elapsed) / 1000, 3)}
            if len(sure(part, name)) == n else None}


def history(r):
    f = r["facts"]
    n, p = f["records"], r["parameters"]["profile"]
    ordinary = [i for i in range(n) if event(i, p) == "steady"]
    publication = history_series(r, "publish", n, ordinary)
    publication["pauses_ms"] = {str(k): timings(r, "publish", [k])
                                for k in range(n) if event(k, p) != "steady"}
    audit, bridges = {}, {}
    for mode in driver.MODES:
        part = r[mode]
        audit[mode] = {**history_series(part, "receive", n, range(n)), "records_kept": f["kept"][mode],
                       "reopen": {**timings(part, "reopen"),
                                  "switch_from": "archive" if mode == "compact" else "compact"},
                       "database_bytes": growth(part, n),
                       "rss_kib_per_record": round((part["snapshots"][str(n)]["service"]["rss_kib"]
                                                    - part["snapshots"]["0"]["service"]["rss_kib"]) / n, 3),
                       "peak_kib": {step: part["snapshots"][key]["service"]["peak_kib"]
                                    for step, key in [("end", str(n)), ("reopen", "reopen")]}}
    for gap, part in r["bridge"].items():
        bridges[gap] = {"bytes": part["bridge_bytes"], "reader_ms": timings(part, "receive"),
                        "offline_compare_ms": timings(part, "compare"), "peak_kib": memory(part)}
    return {"source": "measured", "records": n, "document_bytes": f["document_bytes"],
            "root_generation_s": timings(r, "create", scale=1000),
            "application_bytes": f["application_bytes"], "publish_ms": publication,
            "retry_ms": timings(r, "retry"), "read_ms": timings(r, "read"),
            "inspect_ms": timings(r, "inspect"), "audit_ms": audit, "bridge": bridges,
            "bytes": {"package": f["package_bytes"], "skip_entry": f["skip_bytes"],
                      "publisher": growth(r, n)},
            "memory_kib": {**memory(r, r["compact"], r["archive"], *r["bridge"].values()),
                           "publisher_peak": memory(r)["service"]}}


def check_series(part, name, count, backend=False):
    fields = ["_ms", "_cpu_ms", "_wait_ms"]
    if backend:
        fields += ["_backend_cpu_ms", "_backend_wait_ms"]
    if (any(len(part[name + key]) != count for key in fields)
            or any(not 0 <= int(i) < count for i in part[name + "_doubt_ms"])):
        sys.exit(f"incomplete series for {name}")


def validate(r, name):
    params = driver.CASES[name]
    f = r["facts"]
    if r["case"] != name or r["parameters"] != params or "stopped" in r:
        sys.exit(f"wrong or unfinished case for {name}")
    shape = layout(params["profile"])
    del shape["signer_store_bytes"]
    if f["layout"] != shape:
        sys.exit(f"wrong profile layout for {name}")
    if "signatures" in params:
        n, keys = params["signatures"], params["keys"]
        expected = [[o, event(o, params["profile"])] for o in range(1, n)
                    if event(o, params["profile"]) != "steady"]
        if (f["run_signatures"] != n or f["run_events"] != expected or len(r["offline"]) != keys
                or f["offline_verified"] != n + 2 * (keys - 1)):
            sys.exit(f"wrong number of signatures or pauses for {name}")
        check_series(r, "create", keys)
        check_series(r, "first", keys, True)
        for step in ("serve", "recover", "restart"):
            check_series(r, step, keys - 1, step == "restart")
        check_series(r["run"], "sign", n - 1, True)
        # A lost snapshot could silently lower either memory limit.
        for part, expected in [(r, range(1, keys)), (r["run"], {0, 1, n, *range(512, n, 512)})]:
            points = part["snapshots"]
            if set(points) != set(map(str, expected)):
                sys.exit(f"incomplete signing snapshots for {name}")
            for point in points.values():
                if any(not process.get("peak_kib") for process in
                       (point.get("service", {}), point["postgres"].get("backend", {}))):
                    sys.exit(f"missing signing peak for {name}")
        if f["exhausted"] != (n == 2 ** shape["capacity_log2"]):
            sys.exit(f"unexpected exhaustion result for {name}")
        if f["exhausted"]:
            check_series(r["run"], "exhausted", 1, True)
        for i, part in enumerate(r["offline"]):
            check_series(part, "verify", 2 if i else n)
    else:
        n = params["records"]
        if (f["package_bytes"] != shape["signature_bytes"] + 112 or f["skip_bytes"] != 64 + 4 * shape["depth"]
                or f["records"] != n or f["offline_verified"] != n or f["kept"] != {"compact": 1, "archive": n}
                or sorted(map(int, r["bridge"])) != driver.gaps(n)):
            sys.exit(f"incomplete history for {name}")
        for step in ("create", "serve", "recover", "retry"):
            check_series(r, step, 1, step == "retry")
        for step in ("publish", "read", "inspect"):
            check_series(r, step, n, step != "inspect")
        for mode in driver.MODES:
            check_series(r[mode], "receive", n, True)
            check_series(r[mode], "reopen", 1, True)
        if (r["snapshots"][str(n)]["bytes"]["publications"] != n
                or r["compact"]["snapshots"][str(n)]["bytes"]["retained"] != 1
                or r["archive"]["snapshots"][str(n)]["bytes"]["retained"] != n + 1):
            sys.exit(f"wrong database counts for {name}")
        for gap, part in r["bridge"].items():
            if part["bridge_bytes"] != int(gap) * f["skip_bytes"]:
                sys.exit(f"wrong bridge length for {name}")
            check_series(part, "receive", params["repeat"], True)
            check_series(part, "compare", params["repeat"])


def summary(cases, expected=driver.STANDARD):
    if set(cases) != set(expected):
        sys.exit("wrong PostgreSQL cases: " + ", ".join(sorted(set(cases) ^ set(expected))))
    base.one_set({key: {"postgres": r} for key, r in cases.items()})
    first = next(iter(cases.values()))["environment"]
    store = first["store"]["mount"].split()[1]
    shared = ("performance_cpus", "efficiency_cpus", "workers", "payload")
    machine = {k: first[k] for k in base.SAME + shared}
    machine.update({k: first["store"][k] for k in ("mount", "drive", "postgres")})
    pg = machine["postgres"]
    if (not pg["server_version"].startswith("17.") or
            any(pg[k] != "on" for k in ("fsync", "full_page_writes", "synchronous_commit"))):
        sys.exit("expected PostgreSQL 17 with flushed commits and full page writes")
    runs, profiles, histories = [], {}, {}
    for name, r in sorted(cases.items()):
        validate(r, name)
        env = r["environment"]
        if (any(env[key] != machine[key] for key in shared)
                or r["facts"]["document_bytes"] != env["payload"]["document_bytes"]
                or r["facts"]["application_bytes"] != len(driver.APP)):
            sys.exit(f"inconsistent CPU or workload for {name}")
        if (any(env["store"][key] != machine[key] for key in ("mount", "drive", "postgres"))
                or env["store"]["kind"] != "cylorService" or env["doubt_limit"] != DOUBT):
            sys.exit("inconsistent storage or timing method")
        runs.append({"case": name, "store": store, "date": env["date"], "seconds": r["seconds"],
                     "pinned_cpu": env["pinned_cpu"], "pg_cpu": env["store"]["pg_cpu"],
                     "load_average": env["load_average"].split()[0], "commit": env["commit"],
                     "offline_verified": r["facts"]["offline_verified"]})
        profile = name.split("-")[1]
        if name.startswith("sign-"):
            profiles[profile] = signing(r, store)
        else:
            histories[profile] = {store: history(r)}
    return {"about": {"made_by": "security/model/bench_postgres_report.py", "store": store,
                      "cpu": "service or offline verifier alone", "backend_cpu": "persistent session alone",
                      "elapsed": "wall minus runnable waits", "blocked": "elapsed minus cpu, including PostgreSQL",
                      "quantiles": "p95 from 100 samples, p99 from 500"},
            "machine": machine, "runs": runs, "profiles": profiles, "history": histories,
            "skipped": SKIPPED, "unmeasured": UNMEASURED}


def comparison(profile):
    """Recompute the local baseline from ext4 alone, including for 0x01."""
    r = json.loads((base.CASES / f"sign-{profile}.ext4.json").read_text())
    result = base.signing(int(profile, 16), {"ext4": r}, None)
    result["restart_through_reply_s"] = stats([
        (base.single(key, "reopen", 1) + base.single(key, "restart", 1)) / 1000
        for key in r["keys"] if "restart_ms" in key and sure(key, "restart") and sure(key, "reopen")])
    return result


def seconds(s):
    return "-" if s is None else f"{s:.3f}"


def latency(t):
    return num(t["elapsed"]["median"])


def pair(service, local):
    return seconds(service["median"]) + " / " + seconds(local["median"])


def matched(service, local, name, positions):
    """Compare only records that pass the timing cutoff on both stores."""
    kept = sure(local, name, sure(service, name, positions))
    return [len(kept), latency(timings(service, name, kept)), latency(timings(local, name, kept))]


def runs(data):
    return table(["Case", "Start UTC", "Minutes", "Service core", "PG core", "Load", "Verified"],
                 [[r["case"], r["date"][:19].replace("T", " "), num(r["seconds"] / 60),
                   r["pinned_cpu"], r["pg_cpu"], r["load_average"], r["offline_verified"]]
                  for r in data["runs"]])


def sizing(data):
    store = data["about"]["store"]
    rows = []
    for name, sign in data["profiles"].items():
        peak = sign["memory_kib"]
        steady = sign["steady_ms"][store]
        publication = data["history"][name][store]["bytes"]["publisher"]
        rows.append([name, peak["service"], peak["backend"], latency(steady), num(steady["wall"]["median"]),
                     seconds(sign["restart_through_reply_s"]["max"]),
                     num(publication["database_per_item"]), num(publication["wal_per_item"])])
    return table(["Profile", "Service KiB", "Backend KiB", "Elapsed ms", "Wall ms", "Max restart s",
                  "DB B/publication", "WAL B/publication"], rows)


def coverage(*batches):
    """Accepted samples / attempts for the calculator, including matched restarts."""
    def counts(*series):
        kept = sum(s["elapsed"]["n"] for s in series)
        return f"{kept}/{kept + sum(s['left_out_in_doubt'] for s in series)}"

    rows = []
    for batch in batches:
        store = batch["about"]["store"]
        for name, sign in batch["profiles"].items():
            history = batch["history"][name][store]

            restart = sign["restart_s"]
            pairs = restart["elapsed"]["n"] + restart["left_out_in_doubt"]
            bottom = next((p for p in sign["pauses"] if p["event"] == "bottom-rollover"), None)
            rows.append([name, counts(sign["root_generation_s"], history["root_generation_s"]),
                         counts(sign["first_signature_s"]), counts(sign["steady_ms"][store]),
                         f"{sign['restart_through_reply_s']['n']}/{pairs}", counts(bottom) if bottom else "-",
                         counts(history["publish_ms"]["per_record"]),
                         *[counts(history["audit_ms"][mode]["per_record"]) for mode in driver.MODES]])
    return table(["Profile", "Create", "First", "Steady", "Restart", "Bottom", "Publish", "Compact", "Archive"],
                 sorted(rows))


def tables(data, cases):
    store = data["about"]["store"]
    setup, steady, database, restarts, peaks = [], [], [], [], []
    audits, lengths, bridges, allocation, history_peaks = [], [], [], [], []
    overlaps = []
    for p, s in data["profiles"].items():
        local = comparison(p)

        def compare(key):
            return pair(s[key]["elapsed"], local[key]["elapsed"])

        def rollover(profile):
            return next((x["elapsed"] for x in profile["pauses"] if x["event"] == "bottom-rollover"), None)

        setup.append([p, compare("root_generation_s"), compare("first_signature_s"), compare("restart_s"),
                      pair(s["restart_through_reply_s"], local["restart_through_reply_s"]),
                      pair(rollover(s), rollover(local)) if rollover(s) else "exhausted"])
        restarts.append([p, seconds(s["serve_s"]["elapsed"]["median"]), latency(s["recover_ms"]),
                         s["restart_through_reply_s"]["n"]])
        t = s["steady_ms"][store]
        if not t["cpu"]["n"]:
            sys.exit(f"no reliable steady signing requests for {p}")
        steady.append([p, t["cpu"]["n"], t["left_out_in_doubt"], three(t["elapsed"]),
                       three(local["steady_ms"]["ext4"]["elapsed"]), num(t["cpu"]["median"]),
                       num(t["backend_cpu"]["median"]), num(t["wall"]["median"]),
                       f'{t["waiting_share"]:.1%}'])
        b = s["database_bytes"]
        database.append([p, b["empty"], b["root"], b["database_start"], b["certificates"],
                         b["database_end"], b["database_per_item"], num(b["wal_per_item"])])
        h = data["history"][p][store]
        for case, peak in [("sign", s["memory_kib"]), ("history", h["memory_kib"])]:
            peaks.append([case, p, *[mib(peak[k]) for k in
                          ("service", "backend", "primary", "checkpointer", "background writer", "walwriter")]])
        n = h["records"]
        history_peaks.append([p, n, mib(h["memory_kib"]["publisher_peak"]),
                              *[mib(h["audit_ms"][mode]["peak_kib"][key]) for mode, key in
                                [("compact", "end"), ("archive", "end"), ("archive", "reopen")]]])
        for mode, part in [("publish", h["publish_ms"]), *h["audit_ms"].items()]:
            t = part["per_record"]
            audits.append([p, mode, n, t["left_out_in_doubt"], three(t["elapsed"]),
                           num(t["cpu"]["median"]), num(t["backend_cpu"]["median"]),
                           num(t["wall"]["median"]),
                           latency(part["reopen"]) if "reopen" in part else "-"])
            points = part["by_records"]

            def last(k):
                a = points[str(k)]
                return f'{num(a["elapsed"])} / {mib(a["service_kib"])} / {mib(a["backend_kib"])}'

            lengths.append([p, mode, last(128), last(512), last(1024), last(n) if n > 1024 else "-",
                            part["elapsed_fit"]["per_committed_row_us"]])
            b = h["bytes"]["publisher"] if mode == "publish" else part["database_bytes"]
            allocation.append([p, mode, n, b["database_start"], b["database_end"],
                               num(b["database_per_item"]), num(b["wal_per_item"])])
        if p in ("0x01", "0x22"):
            local_case = json.loads((base.CASES / f"history-{p}.ext4.json").read_text())
            pg_case = cases[f"history-{p}"]
            rows = local_case["facts"]["records"]
            for mode in ("publish", *driver.MODES):
                name = "publish" if mode == "publish" else "receive"
                last = range(rows - 64, rows)
                local_part = local_case if name == "publish" else local_case[mode]
                service_part = pg_case if name == "publish" else pg_case[mode]
                overlaps.append([p, mode, rows, *matched(service_part, local_part, name, last)])
        for gap, b in h["bridge"].items():
            t = b["reader_ms"]
            bridges.append([p, gap, b["bytes"], t["cpu"]["n"], base.spread(t["elapsed"]),
                            num(t["cpu"]["median"]), latency(b["offline_compare_ms"]),
                            mib(b["peak_kib"]["service"]), mib(b["peak_kib"]["backend"])])
    return {
        "setup": table(["Profile", "Create", "First", "Next after restart", "Restart through reply",
                        "Bottom rollover"], setup),
        "restarts": table(["Profile", "Serve (s)", "Recover (ms)", "Complete restarts"], restarts),
        "steady": table(["Profile", "Kept", "Omitted", "Service", "Test store", "Signer CPU",
                         "Backend CPU", "Wall", "Wait share"], steady),
        "database": table(["Profile", "Empty", "New root", "After first", "Certificate payload",
                           "End", "Per later signature", "WAL per later signature"], database),
        "audits": table(["Profile", "Operation", "Rows", "Omitted", "Elapsed (ms)", "Service CPU (ms)",
                         "Backend CPU (ms)", "Wall (ms)", "Switch to reader (ms)"], audits),
        "lengths": table(["Profile", "Operation", "128", "512", "1,024", "Final if longer",
                          "Time slope (µs/row)"], lengths),
        "overlap": table(["Profile", "Operation", "Ending at", "Matched", "Service (ms)", "Test store (ms)"],
                         overlaps),
        "allocation": table(["Profile", "Operation", "Rows", "Start", "End", "Per record", "WAL per record"],
                            allocation),
        "bridges": table(["Profile", "Skipped", "Proof bytes", "Kept", "Reader (ms)", "Service CPU (ms)",
                          "Compare (ms)", "Service MiB", "Backend MiB"], bridges),
        "history-peaks": table(["Profile", "Records", "Published", "Compact", "Archive", "Archive reopened"],
                               history_peaks),
        "peaks": table(["Case", "Profile", "Service", "Backend", "Primary", "Checkpointer",
                        "Background writer", "WAL writer"], peaks),
        "runs": runs(data),
        "skipped": table(["Skipped", "Reason"], [[x["run"], x["why"]] for x in SKIPPED]),
        "unmeasured": table(["No measurement", "For sizing"], [[x["cost"], x["use"]] for x in UNMEASURED]),
    }


def tree_samples(record, name):
    """Check matched transcripts and group process samples by phase."""
    params = trees.CASES[name]
    n, profile = params["signatures"], params["profile"]
    config, env = record["parameters"], record["environment"]
    cpus, pg_cpu = set(config["cpus"]), config["pg_cpu"]
    pg = record["serial"]["postgres"]
    if (record["case"] != name or any(config[k] != v for k, v in params.items())
            or env["uncommitted"] or "stopped" in record or len(cpus) != 4
            or pg_cpu in cpus or not (cpus | {pg_cpu}).issubset(config["allowed"])
            or env["pinned_cpu"] != config["cpus"][0] or env["store"]["pg_cpu"] != pg_cpu
            or record["parallel"]["postgres"] != pg or not pg["server_version"].startswith("17.")
            or any(pg[k] != "on" for k in ("fsync", "full_page_writes", "synchronous_commit"))):
        sys.exit(f"invalid paired service run: {name}")
    depth, width, *_ = cylor.decode_profile(profile)
    sweep = [(event(i, profile), i) for i in range(n) if event(i, profile) != "steady"]
    sweep.append(("last", n - 1))
    expected = [[("create", None), *sweep]] + [
        [("create", None), ("first", 0), ("serve", None), ("recover", None), ("next", 1)]
    ] * (params["keys"] - 1)
    modes = {}
    for mode in ("serial", "parallel"):
        groups = modes[mode] = defaultdict(list)
        keys = record[mode]["keys"]
        if len(keys) != len(expected):
            sys.exit(f"missing service key: {name}")
        for i, key in enumerate(keys):
            samples = key["samples"]
            if ([(r["event"], r.get("ordinal")) for r in samples] != expected[i]
                    or key["offline_verified"] != (2 if i else n)
                    or key["model_verified"] != sum(o is not None for _, o in expected[i])
                    or key["exhausted"] != (n == width ** depth and i == 0)):
                sys.exit(f"incomplete service sweep: {name}, key {i}")
            reference = record["serial"]["keys"][i]
            if (len(key["key_and_signatures_sha512"]) != 128
                    or key["key_and_signatures_sha512"] != reference["key_and_signatures_sha512"]):
                sys.exit(f"service transcript mismatch: {name}, key {i}")
            certs = None
            for r, other in zip(samples, reference["samples"]):
                if min(r["wall_ms"], r["cpu_ms"], r["peak_kib"]) <= 0:
                    sys.exit(f"invalid service sample: {name}")
                if "ordinal" in r:
                    current = r["certificates_sha512"]
                    if (current != other["certificates_sha512"] or len(current) != 128
                            or (certs is not None and (current != certs) != (r["event"] == "bottom-rollover"))):
                        sys.exit(f"certificate mismatch: {name}, key {i}")
                    certs = current
                groups[r["event"]].append(r)
            if i:
                # Add the three phases of this key before taking either median.
                total = {k: sum(r[k] for r in samples[-3:]) for k in ("wall_ms", "cpu_ms")}
                groups["restart"].append(dict(total, peak_kib=samples[-1]["peak_kib"]))
    return modes


def tree_table():
    phases = {"create": "Create", "first": "First signature", "serve": "Serve",
              "recover": "Recover", "next": "Next signature", "restart": "Restart through reply",
              "block-switch": "Block switch", "bottom-rollover": "Bottom rollover"}
    rows = []
    build = None
    for name in trees.CASES:
        r = json.loads((ROOT / "trees" / f"{name}.json").read_text())
        env = r["environment"]
        binaries = tuple(env["binary_sha256"][exe] for exe in trees.EXECUTABLES)
        identity = (binaries, env["cpu"], env["store"]["mount"], env["store"]["drive"],
                    r["serial"]["postgres"])
        if build is not None and identity != build:
            sys.exit("mixed service binaries, machine or storage in paired runs")
        build = identity
        modes = tree_samples(r, name)
        for phase, label in phases.items():
            if phase not in modes["serial"]:
                continue
            pair = [modes[m][phase] for m in ("serial", "parallel")]
            costs = [" / ".join(num(median(s[k] for s in samples)) for samples in pair)
                     for k in ("wall_ms", "cpu_ms")]
            peaks = " / ".join(mib(max(s["peak_kib"] for s in samples)) for samples in pair)
            rows.append([name.split("-")[1], label, len(pair[0]), *costs, peaks])
    return table(["Profile", "Phase", "Pairs", "Wall (ms)", "Service CPU (ms)", "Peak (MiB)"], rows)


def check_archive_memory(snapshot):
    for process in ("service", "backend"):
        mem = snapshot[process]
        if not 0 < mem["rss_kib"] <= mem["peak_kib"]:
            sys.exit(f"invalid archive memory: {process}")


def validate_archive(r, name, baseline=archives.BASE):
    probe = name == "phases"
    params = archives.CASES["large-0x01" if probe else name]
    env, facts = r["environment"], r["facts"]
    db = env["store"]["postgres"]
    pg_cpu = env["store"]["pg_cpu"]
    hashes = env["binary_sha256"]
    if (r["case"] != name or "stopped" in r or env["uncommitted"]
            or any(r["parameters"][k] != v for k, v in params.items())
            or len(env["commit"]) != 40 or env["commit"] == baseline
            or env["baseline"] != baseline or env["doubt_limit"] != DOUBT
            or r["parameters"].get("baseline", archives.BASE) != baseline
            or r["parameters"].get("probe", False) != probe
            or env["pinned_cpu"] == pg_cpu or r["parameters"]["pg_cpu"] != pg_cpu
            or not db["server_version"].startswith("17.")
            or any(db[k] != "on" for k in ("fsync", "full_page_writes", "synchronous_commit"))
            or hashes["baseline"] == hashes["packed"]
            or any(len(hashes[k]) != 64 for k in (*archives.BUILDS, "cylorRef"))
            or facts["verified"] != params["records"]
            or facts["document_bytes"] != params.get("document_bytes", 32)
            or env["payload"] != dict(document_bytes=facts["document_bytes"], application_bytes=len(driver.APP))
            or len(facts["transcript_sha256"]) != 64 or len(facts["commitment"]) != 128):
        sys.exit(f"invalid archive comparison: {name}")
    package = cylor.sizes(params["profile"])[1] + 112
    if probe:
        packed = params["records"] * (facts["document_bytes"] + package)
        if facts["packed_bytes"] != packed or facts["charge"] != packed + 160 * params["records"]:
            sys.exit("wrong packed payload or charge")
        return
    if facts["package_bytes"] != package:
        sys.exit(f"invalid package length: {name}")

    for build in archives.BUILDS:
        arm = r[build]
        check_archive_memory(arm["start"])
        check_archive_memory(arm["audited"])
        if [run["reader"] for run in arm["runs"]] != [2 + i % 2 for i in range(archives.REPEATS)]:
            sys.exit(f"unmatched archive readers: {name}")
        if min(arm["audit_s"][k] for k in ("wall", "service", "backend")) <= 0:
            sys.exit(f"invalid audit: {name}")
        for run in arm["runs"]:
            for direction in ("to_archive", "to_compact"):
                sample = run[direction]
                check_series(sample, "switch", 1, backend=True)
                check_archive_memory(sample["before"])
                check_archive_memory(sample["after"])


def switch_costs(r, direction):
    """Retain every wall and process clock. Adjust only jointly usable pairs."""
    arms = [[run[direction] for run in r[build]["runs"]] for build in archives.BUILDS]
    kept = [i for i, pair in enumerate(zip(*arms)) if all(sure(s, "switch") for s in pair)]
    raw = [" / ".join(num(median(s[k][0] for s in arm)) for arm in arms)
           for k in ("switch_ms", "switch_cpu_ms", "switch_backend_cpu_ms")]
    adjusted = [stats([arm[i]["switch_ms"][0] - arm[i]["switch_wait_ms"][0]
                       for i in kept])["median"] for arm in arms]
    wall, service, backend = raw
    return [service, backend, len(kept), " / ".join(map(num, adjusted)) if kept else "-", wall]


def archive_tables(prefix):
    baseline, labels = {
        "archive": (archives.BASE, archives.BUILDS),
        "load": (archives.PACKED_BASE, ("packed", "bounded")),
        "audit": (archives.AUDIT_BASE, ("bounded", "direct")),
    }[prefix]
    cases = {name: json.loads((ROOT / (prefix + "s") / f"{name}.json").read_text())
             for name in archives.CASES}
    base.one_set({name: {"postgres": r} for name, r in cases.items()})
    memory_rows, switches, clocks = [], [], []
    first = next(iter(cases.values()))["environment"]
    for name, r in cases.items():
        validate_archive(r, name, baseline)
        env = r["environment"]
        if any(env["store"][k] != first["store"][k] for k in ("mount", "drive", "postgres")):
            sys.exit("mixed archive storage or PostgreSQL settings")
        profile = name.split("-")[1]
        if name.startswith("large-"):
            profile += " (1 MiB)"
        for build, label in zip(archives.BUILDS, labels, strict=True):
            arm = r[build]
            cells = []
            for process in ("service", "backend"):
                peak = max(run["to_archive"]["after"][process]["peak_kib"] for run in arm["runs"])
                audited = arm["audited"][process]
                rss = mib(audited["rss_kib"])
                if prefix != "archive":
                    rss += " / " + mib(audited["peak_kib"])
                cells += [rss, mib(peak)]
            compact = median(run["to_compact"]["after"]["service"]["rss_kib"] for run in arm["runs"])
            row = [profile, r["facts"]["verified"], label, *cells, mib(compact)]
            if prefix != "audit":
                row.append(num(arm["audit_s"]["service"]))
            memory_rows.append(row)
        if prefix == "audit":
            clocks.append([profile] + [" / ".join(num(r[b]["audit_s"][k]) for b in archives.BUILDS)
                                       for k in ("service", "backend", "wall")])
        for target in ("archive", "compact"):
            switches.append([profile, target, *switch_costs(r, "to_" + target)])
    rss, peak = ("RSS", "peak") if prefix == "archive" else ("audit RSS / peak", "reopen peak")
    columns = ["Profile", "Records", "Build", f"Service {rss}", f"Service {peak}",
               f"Backend {rss}", f"Backend {peak}", "Service RSS back on compact"]
    made = {}
    if prefix == "audit":
        made["audit-clocks"] = table(["Profile", "Service CPU", "Backend CPU", "Wall"], clocks)
        probe = json.loads((ROOT / "audits/phases.json").read_text())
        made["audit-phases"] = audit_phase_table(probe, first)
    else:
        columns.append("Audit service CPU (s)")
    return {
        **made,
        f"{prefix}-memory": table(columns, memory_rows),
        f"{prefix}-switches": table(["Profile", "Switch to", "Service CPU", "Backend CPU",
                                    "Pairs kept", "Adjusted elapsed", "Raw wall"], switches),
    }


def audit_phase_table(r, timed):
    """A separate instrumented build of the same sources, one trace per receive."""
    validate_archive(r, "phases", archives.AUDIT_BASE)
    env = r["environment"]
    if (any(env[k] != timed[k] for k in base.SAME if k != "binary_sha256")
            or env["binary_sha256"]["cylorRef"] != timed["binary_sha256"]["cylorRef"]
            or any(env["binary_sha256"][b] == timed["binary_sha256"][b] for b in archives.BUILDS)
            or env["store"]["postgres"] != timed["store"]["postgres"]):
        sys.exit("audit probe and timed builds do not match")
    rows = {stage: [stage] for stage in bench_audit.boundaries(True)}
    for build in archives.BUILDS:
        arm = r[build]
        check_archive_memory(arm["start"])
        check_archive_memory(arm["audited"])
        receives = arm["receives"]
        expected = bench_audit.boundaries(build == "baseline")
        if len(receives) != r["facts"]["verified"]:
            sys.exit("missing audit request")
        for request in receives:
            check_archive_memory(request["after"])
            stages = request["stages"]
            if (list(stages) != expected
                    or any(not 0 < s["rss_kib"] <= s["peak_kib"] for s in stages.values())):
                sys.exit(f"missing or invalid receive stage: {build}")
        for phase, row in rows.items():
            if phase not in expected:
                row.extend(["-"] * 3)
                continue
            values = [request["stages"][phase] for request in receives]
            row.extend([mib(values[0]["rss_kib"]), mib(values[0]["peak_kib"]),
                        mib(max(v["peak_kib"] for v in values))])
    return table(["Boundary", "bounded first RSS", "bounded first peak", "bounded highest peak",
                  "Direct first RSS", "Direct first peak", "Direct highest peak"], list(rows.values()))


def phase_table(r):
    validate_archive(r, "phases", archives.PACKED_BASE)
    labels = {"baseline": "packed", "packed": "bounded", "split": "packed replay"}
    rows = []
    for build, label in labels.items():
        samples = r[build]["samples"]
        batches = [1] * 17 if build == "packed" else [16, 1]
        expected = [("start", 0)]
        for i, n in enumerate(batches):
            expected.append(("fetch", n))
            if build == "split" and not i:
                expected.extend([("unhex", 0), ("pack", 1 << 20)])
            expected.append(("decoded", n))
        expected.extend([("loaded", 0), ("verified", 0)])
        if ([(s["phase"], s["n"]) for s in samples] != expected
                or any(not 0 < s["rss_kib"] <= s["peak_kib"] for s in samples)):
            sys.exit(f"missing or invalid archive phase: {label}")
        if build == "split":
            samples = samples[:4]
        for phase in dict.fromkeys(s["phase"] for s in samples):
            group = [s for s in samples if s["phase"] == phase]
            rows.append([label, phase, len(group), mib(group[0]["rss_kib"]),
                         mib(max(s["peak_kib"] for s in group))])
    return table(["Build", "Boundary", "Samples", "First RSS", "Highest interval peak"], rows)


def load(directory):
    cases = {}
    for path in sorted((directory / "cases").glob("*.json")):
        if path.name.endswith(".partial.json"):
            continue
        record = json.loads(path.read_text())
        name = record["case"]
        if name in cases:
            sys.exit(f"duplicate case for {name}")
        cases[name] = record
    return cases


def main():
    cases = load(ROOT)
    data = summary(cases)
    # Check each build independently. Never pool samples from different builds.
    extra = summary(load(EXTRA), driver.SIZING)
    check_service_batches(data, extra)
    made = tables(data, cases)
    made["tree-builds"] = tree_table()
    for prefix in ("archive", "load", "audit"):
        made.update(archive_tables(prefix))
    made["load-phases"] = phase_table(json.loads((ROOT / "loads/phases.json").read_text()))
    made.update({"sizing-runs": runs(extra), "sizing": sizing(extra), "coverage": coverage(data, extra)})
    report = REPORT.read_text()
    if set(made) != {m[2] for m in base.BLOCK.finditer(report)}:
        sys.exit("report and generated table names differ")
    report = base.BLOCK.sub(lambda m: m[1] + made[m[2]] + "\n" + m[3], report)
    for path, body in [(SUMMARY, compact_json(data) + "\n"), (EXTRA / "summary.json", compact_json(extra) + "\n"),
                       (REPORT, report)]:
        if "--check" in sys.argv:
            if path.read_text() != body:
                sys.exit(f"out of date: {path.name}")
        else:
            path.write_text(body)
    print("PostgreSQL summary and tables match the cases")


if __name__ == "__main__":
    main()
