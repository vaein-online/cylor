"""Size one shared Cylor v3 root against the recorded Lean benchmark. See SIZING.md."""

import argparse
from dataclasses import dataclass
from decimal import Decimal
import json
from math import ceil
import re

from bench_tables import DATA, SUMMARY, check_service_batches
from profile_defaults import CANDIDATES, MARGIN_PERCENT, recommend, required_positions


@dataclass(frozen=True)
class Workload:
    per_day: int
    days: int
    margin_percent: int = MARGIN_PERCENT

    @property
    def demand(self):
        return self.per_day * self.days

    @property
    def extra(self):
        return (self.demand * self.margin_percent + 99) // 100


@dataclass(frozen=True)
class Limits:
    signature_bytes: int | None = None
    key_bytes: int | None = None
    memory_kib: int | None = None
    setup_ms: int | None = None
    rollover_ms: int | None = None
    backend_kib: int | None = None
    restart_ms: int | None = None


@dataclass(frozen=True)
class Rollover:
    interval: int
    measured_ms: int | None
    fixture_ms: int | None


@dataclass(frozen=True)
class Plan:
    code: int
    depth: int
    width: int
    capacity: int
    lost: int
    needed: int
    nominal_days: int
    budgeted_days: int
    key_bytes: int
    signature_bytes: int
    signer_bytes: int | None
    package_bytes: int
    skip_bytes: int
    service: bool
    memory_kib: int | None
    setup_ms: int | None
    first_ms: int | None
    rollovers: tuple[Rollover, ...]
    backend_kib: int | None
    restart_ms: int | None
    steady_ms: Decimal | None

    @property
    def name(self):
        return f"0x{self.code:02x}"

    @property
    def spare(self):
        return self.capacity - self.needed

    def check(self, limits):
        """A known failure is decisive even when some other limit is untested."""
        failed, missing = [], []

        def check_max(label, value, maximum):
            if maximum is None:
                return
            if value is None:
                missing.append(label)
            elif value > maximum:
                failed.append(f"{label} {value:,} > {maximum:,}")

        if self.spare < 0:
            failed.append(f"short by {count(-self.spare, 'position')}")
        check_max("signature B", self.signature_bytes, limits.signature_bytes)
        check_max("key B", self.key_bytes, limits.key_bytes)
        check_max("service KiB" if self.service else "signer KiB", self.memory_kib, limits.memory_kib)
        check_max("backend KiB", self.backend_kib, limits.backend_kib)
        check_max("setup ms", self.setup_ms, limits.setup_ms)
        check_max("restart ms", self.restart_ms, limits.restart_ms)
        for pause in self.rollovers:
            check_max(f"rollover at {pause.interval:,} (ms)", pause.measured_ms, limits.rollover_ms)
        if failed:
            return "rejected", ", ".join(failed)
        if missing:
            return "untested", ", ".join(missing)
        return "fits", ""


def whole_ms(value, scale=1):
    """Round the exact decimal duration up to the smallest inclusive ms cap."""
    return None if value is None else ceil(value * scale)


def rollovers(data, depth, width):
    # Only the long gapless run has an observed upper rollover. Fixture jumps
    # can open several levels at once, with the certifying slot uncached.
    measured, fixture = {}, {}
    for event in data.get("pauses", []):
        if event["unit"] != "s":
            continue
        duration = whole_ms(event.get("elapsed", {}).get("max"), 1000)
        if duration is None:
            continue
        kind = event["event"]
        if event["source"] == "measured" and kind in ("bottom-rollover", "upper-rollover"):
            interval = width if kind == "bottom-rollover" else width ** 2
            measured[interval] = max(measured.get(interval, 0), duration)
        elif event["source"] == "fixture" and kind.startswith("upper-rollover"):
            ordinal, = event["ordinals"]
            fixture[ordinal] = max(fixture.get(ordinal, 0), duration)
    for level in range(1, depth):
        interval = width ** level
        yield Rollover(interval, measured.get(interval), fixture.get(interval))


def service_peaks(data):
    """Use only the service cases. Root creation also precedes publication."""
    memory = data.get("memory_kib", {})
    creates = [case.get("root_generation_s", {}).get("elapsed", {}).get("max")
               for case in (data, data.get("history", {}))]
    setup = max((x for x in creates if x is not None), default=None)
    first = data.get("first_signature_s", {}).get("elapsed", {}).get("max")
    restart = data.get("restart_through_reply_s", {}).get("max")
    return {"signer_kib": memory.get("service"), "backend_kib": memory.get("backend"),
            "setup_ms": None if setup is None else setup * 1000,
            "first_ms": None if first is None else first * 1000,
            "restart_ms": None if restart is None else restart * 1000}


def plan(code, workload, data, *, service=False):
    """Count v3 records and revision 2 bytes directly from the two nibbles."""
    high, low = divmod(code, 16)
    depth, bits = high + 1, 9 + low
    width, capacity = 1 << bits, 1 << (bits * depth)
    height = 10 if bits < 16 else 16 if bits < 20 else 20
    trees = 1 << max(0, bits - height)
    descriptor = 64 + 132 * trees
    key = 69 + descriptor
    message = 4 + 64 + (4 + 64 + 131 * 64 + height * 64)
    certificate = message + descriptor
    signature = 1 + (depth - 1) * certificate + message
    # Local image after the first plain signature (bench_reference.layout).
    signer = None if service else 152 + key + (depth - 1) * (1 + certificate)

    lost = capacity // width if depth > 1 else 0
    needed = required_positions(code, workload.demand, workload.margin_percent)
    usable = (capacity - lost) * 100 // (100 + workload.margin_percent)
    peaks = service_peaks(data) if service else data.get("sizing_peaks", {})
    return Plan(code=code, depth=depth, width=width, capacity=capacity, lost=lost, needed=needed,
                nominal_days=capacity // workload.per_day, budgeted_days=usable // workload.per_day,
                key_bytes=key, signature_bytes=signature, signer_bytes=signer,
                package_bytes=signature + 48 + 64, skip_bytes=4 * depth + 64,
                service=service, memory_kib=peaks.get("signer_kib"), setup_ms=whole_ms(peaks.get("setup_ms")),
                first_ms=whole_ms(peaks.get("first_ms")),
                backend_kib=peaks.get("backend_kib"), restart_ms=whole_ms(peaks.get("restart_ms")),
                steady_ms=data.get("steady_median_ms"),
                rollovers=tuple(rollovers(data, depth, width)))


def benchmark():
    summary = json.loads(SUMMARY.read_text(), parse_float=Decimal)
    cases = summary["profiles"] | summary["tall"]
    return summary["machine"], {int(name, 16): data for name, data in cases.items()}


def service_benchmark(root=DATA / "postgres"):
    batches = [json.loads((directory / "summary.json").read_text(), parse_float=Decimal)
               for directory in (root, root / "sizing")]
    check_service_batches(*batches)
    cases = {}
    for summary in batches:
        store = summary["about"]["store"]
        for name, data in summary["profiles"].items():
            code = int(name, 16)
            if code in cases:
                raise ValueError(f"duplicate service profile {name}")
            steady = data.get("steady_ms", {}).get(store, {})
            cases[code] = {**data, "history": summary["history"].get(name, {}).get(store, {}),
                           "steady_median_ms": steady.get("elapsed", {}).get("median")}
    return cases


def evaluate(workload, limits, cases, *, service=False):
    plans = [plan(code, workload, cases.get(code, {}), service=service) for code in range(256)]
    decisions = [p.check(limits) for p in plans]
    eligible = [p.code for p in plans if decisions[p.code][0] == "fits"]
    choice = recommend(workload.demand, workload.margin_percent, eligible=eligible)
    return plans, decisions, choice


def count(value, noun):
    return f"{value:,} {noun}" + ("" if value == 1 else "s")


def number(value):
    return "?" if value is None else f"{value:,}"


def database_details(data):
    def other_peaks(memory):
        return ", ".join(f"{key} {value:,}" for key, value in sorted(memory.items())
                         if key not in ("service", "backend", "publisher_peak"))

    def growth(label, series):
        print(f"  Mean per {label}  database growth {series['database_per_item']:,.2f} B, "
              f"WAL generated {series['wal_per_item']:,.2f} B")

    if not data:
        print("  No database or reader measurements")
        return
    print("  Other PostgreSQL peaks (KiB)  " + other_peaks(data["memory_kib"]))
    db = data["database_bytes"]
    print(f"  Database with schema {db['empty']:,} B, new root {db['root']:,} B, "
          f"after first signature {db['database_start']:,} B")
    growth(f"later plain signature ({db['to'] - db['from']:,} observed)", db)
    history = data["history"]
    if not history:
        print("  No history measurements")
        return
    memory = history["memory_kib"]
    print(f"  Separate history run through {history['records']:,} records of {history['document_bytes']} B each")
    growth("publication", history["bytes"]["publisher"])
    for mode in ("compact", "archive"):
        growth(f"{mode} receipt", history["audit_ms"][mode]["database_bytes"])
    compact, archive = (history["audit_ms"][mode]["peak_kib"] for mode in ("compact", "archive"))
    print("  Historical reader measurements before packed storage. See POSTGRES-BENCHMARK.md for packed archives.")
    print(f"  Cumulative service peaks (KiB)  publish {memory['publisher_peak']:,}, compact {compact['end']:,}, "
          f"archive {archive['end']:,}, archive reopen {archive['reopen']:,}")
    print(f"  History backend peak {memory['backend']:,} KiB. Other PostgreSQL peaks (KiB)  " + other_peaks(memory))


def details(p, decision, demand, data):
    status, reason = decision
    print(f"\n{p.name} ({p.code})  {status}  {reason}".rstrip())
    print(f"  Depth {p.depth}, width {p.width:,}. {p.capacity:,} positions, {p.needed:,} needed "
          f"(includes {p.lost:,} for child loss), {p.spare:,} spare.")
    print(f"  Lifetime in full days  {p.nominal_days:,} nominal, {p.budgeted_days:,} with allowances")
    wire = f"  Public key {p.key_bytes:,} B, detached signature {p.signature_bytes:,} B"
    if p.service:
        print(wire)
        print(f"  Peak service {number(p.memory_kib)} KiB, PostgreSQL backend {number(p.backend_kib)} KiB")
        print(f"  Setup {number(p.setup_ms)} ms, first signature {number(p.first_ms)} ms, "
              f"steady median {number(p.steady_ms)} ms, restart through reply {number(p.restart_ms)} ms")
    else:
        print(f"{wire}, signer image {p.signer_bytes:,} B")
        print(f"  Peak signer {number(p.memory_kib)} KiB, setup {number(p.setup_ms)} ms, "
              f"first signature {number(p.first_ms)} ms")
    if not p.rollovers:
        print("  No rollover before exhaustion")
    for r in p.rollovers:
        fixture = f" (fixture {r.fixture_ms:,} ms)" if r.fixture_ms is not None else ""
        print(f"  Rollover every {r.interval:,} positions  {number(r.measured_ms)} ms{fixture}")
    print(f"  Saving all detached signatures  {p.signature_bytes * demand:,} B")
    print(f"  Revision 2 instead  {p.package_bytes:,} B/package, {p.skip_bytes} B/skipped record in a bridge")
    print(f"  Archive for {count(demand, 'record')}  {p.package_bytes * demand:,} B in packages "
          f"+ {p.skip_bytes * demand:,} B in skip entries")
    if p.service:
        database_details(data)


def report(workload, limits, *, service=False, show=None):
    if service:
        cases = service_benchmark()
    else:
        machine, cases = benchmark()
    plans, decisions, choice = evaluate(workload, limits, cases, service=service)
    print(f"{workload.per_day:,}/day x {count(workload.days, 'day')} = {count(workload.demand, 'signature')}. "
          f"Reserve {workload.extra:,} ({workload.margin_percent}%) plus one root child at depth > 1.")
    caps = [f"{label} {value:,}" for label, value in (
        ("signature B", limits.signature_bytes), ("key B", limits.key_bytes),
        ("service KiB" if service else "signer KiB", limits.memory_kib),
        ("backend KiB", limits.backend_kib), ("restart ms", limits.restart_ms),
        ("setup ms", limits.setup_ms), ("rollover ms", limits.rollover_ms)) if value is not None]
    if caps:
        print("Limits    " + "    ".join(caps))
    fits = [p for p in plans if decisions[p.code][0] == "fits"]
    untested = sum(status == "untested" for status, _ in decisions)
    if choice is not None:
        print(f"Recommended default {plans[choice].name} ({choice}), "
              "the smallest detached signature among eligible defaults.")
    elif fits:
        print("No confirmed fit among the defaults. Inspect the other fits before choosing a profile.")
    elif untested:
        print("No confirmed fit. Some requested limits are untested.")
    else:
        print("No profile fits.")
    print(f"All 256 profiles    {len(fits)} fit    {untested} untested    {256 - len(fits) - untested} rejected")

    if service:
        print("\ncylorService on PostgreSQL 17, one client. Limits apply to plain signing only.")
        print("Separate RSS peaks in KiB. Shared pages and different peak times prevent adding them.")
        print("Elapsed ms, maxima rounded up except steady median. Restart includes the next reply.")
        print("? means unmeasured, - means no rollover. WAL generation is separate from retained space.")
        print("Group   Code  Depth x width   Key B     Sig B   Service   Backend     Setup     First    Steady"
              "   Restart   Bottom    Upper  Decision")
    else:
        print(f"\n{machine['cpu']}, one core, {machine['os']}, cylorRef Linux test store")
        print("Resource limits apply only to this store. For PostgreSQL see security/POSTGRES-BENCHMARK.md.")
        print("Observed maxima in security/bench/summary.json. Elapsed ms rounded up. "
              "? means unmeasured, - means no rollover.")
        print("Group   Code  Depth x width   Key B     Sig B  Peak KiB  Setup ms   Bottom    Upper  Decision")
    others = [p.code for p in sorted(plans, key=lambda p: p.signature_bytes)
              if p.code in cases and p.code not in CANDIDATES]
    for label, codes in (("Default", CANDIDATES), ("Other", others)):
        for code in codes:
            p = plans[code]
            status, reason = decisions[code]
            pauses = [number(r.measured_ms) for r in p.rollovers]
            bottom = pauses[0] if pauses else "-"
            upper = "/".join(pauses[1:]) or "-"
            costs = ([p.memory_kib, p.backend_kib, p.setup_ms, p.first_ms, p.steady_ms, p.restart_ms]
                     if service else [p.memory_kib, p.setup_ms])
            columns = " ".join(f"{number(cost):>9}" for cost in costs)
            print(f"{label:7} {p.name} {p.depth:4} x {p.width:<9,} {p.key_bytes:>5,} {p.signature_bytes:>9,} "
                  f"{columns} {bottom:>8} {upper:>8}  {status}  {reason}".rstrip())

    remaining = [p for p in plans if p.code not in cases and p.code not in CANDIDATES]
    for status in ("fits", "untested", "rejected"):
        group = [p.name for p in remaining if decisions[p.code][0] == status]
        if group:
            sample = " ".join(group[:5]) + (" ..." if len(group) > 5 else "")
            print(f"Unbenchmarked  {status:8} {len(group):3}    {sample}")

    if show is None:
        # Lead with the published choice. Otherwise illustrate a measured
        # alternative first, keeping wire-only fits out of the default list.
        if choice is not None:
            show = [choice]
        elif fits:
            show = [min(fits, key=lambda p: (p.code not in cases, p.signature_bytes)).code]
        else:
            show = []
    for code in show:
        details(plans[code], decisions[code], workload.demand, cases.get(code))
    print("\nUse --profile 0xNN or --all for details. See security/SIZING.md for assumptions.")


def nonnegative(value):
    if not value.isascii() or not value.isdecimal():
        raise argparse.ArgumentTypeError("expected a nonnegative integer")
    return int(value)


def positive(value):
    n = nonnegative(value)
    if n == 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def profile_byte(value):
    if re.fullmatch(r"0[xX][0-9a-fA-F]{2}", value):
        code = int(value, 16)
    else:
        code = nonnegative(value)
    if code > 255:
        raise argparse.ArgumentTypeError("expected a profile byte from 0x00 to 0xff")
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--service", action="store_true", help="use cylorService on PostgreSQL 17 (default Linux test store)")
    parser.add_argument("--per-day", type=positive, required=True, help="total new signatures across this root")
    duration = parser.add_mutually_exclusive_group(required=True)
    duration.add_argument("--days", type=positive, help="whole days of use")
    duration.add_argument("--years", type=positive, help="whole years of 365 days")
    parser.add_argument("--margin-percent", type=nonnegative, default=MARGIN_PERCENT,
                        help="extra demand in whole percent (default %(default)s)")
    limits = parser.add_argument_group("inclusive limits on plain signing")
    limits.add_argument("--max-signature-bytes", type=nonnegative, help="detached v3 signature")
    limits.add_argument("--max-key-bytes", type=nonnegative, help="root public key")
    limits.add_argument("--max-memory-kib", type=nonnegative, help="peak signer or service process RSS in KiB")
    limits.add_argument("--max-backend-kib", type=nonnegative, help="PostgreSQL session peak RSS in KiB (--service)")
    limits.add_argument("--max-restart-ms", type=nonnegative, help="restart through next reply in milliseconds (--service)")
    limits.add_argument("--max-setup-ms", type=nonnegative, help="root generation in elapsed milliseconds")
    limits.add_argument("--max-rollover-ms", type=nonnegative, help="every rollover level in elapsed milliseconds")
    view = parser.add_mutually_exclusive_group()
    view.add_argument("--profile", type=profile_byte, action="append", help="show details for 0xNN or decimal (repeatable)")
    view.add_argument("--all", action="store_true", help="show details for all 256 profiles")
    args = parser.parse_args()
    if not args.service and (args.max_backend_kib is not None or args.max_restart_ms is not None):
        parser.error("--max-backend-kib and --max-restart-ms require --service")
    workload = Workload(args.per_day, args.days or 365 * args.years, args.margin_percent)
    limits = Limits(signature_bytes=args.max_signature_bytes, key_bytes=args.max_key_bytes,
                    memory_kib=args.max_memory_kib, backend_kib=args.max_backend_kib,
                    setup_ms=args.max_setup_ms, rollover_ms=args.max_rollover_ms, restart_ms=args.max_restart_ms)
    report(workload, limits, service=args.service, show=range(256) if args.all else args.profile)


if __name__ == "__main__":
    main()
