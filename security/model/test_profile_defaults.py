"""Check the selection rule, the six examples and their published figures."""

import json
import sys
import unittest

import cylor
from bench_tables import SECURITY, SUMMARY, num, table
from profile_defaults import CANDIDATES, EXAMPLES, recommend, required_positions


class Selection(unittest.TestCase):
    def test_examples(self):
        self.assertEqual(tuple(case.expected for case in EXAMPLES), CANDIDATES)
        sizes = [cylor.sizes(p)[1] for p in CANDIDATES]
        self.assertEqual(sizes, sorted(sizes))
        for case in EXAMPLES:
            with self.subTest(workload=case.workload):
                self.assertEqual(recommend(case.demand), case.expected)

    def test_boundaries(self):
        # Invert the 25% margin with floor division. Keep room for the
        # largest single failed activation even with a zero percent margin.
        for i, profile in enumerate(CANDIDATES):
            depth, width, *_ = cylor.decode_profile(profile)
            capacity = width ** depth
            usable = capacity - (capacity // width if depth > 1 else 0)
            last = usable * 4 // 5
            following = CANDIDATES[i + 1] if i + 1 < len(CANDIDATES) else None
            with self.subTest(profile=hex(profile)):
                self.assertEqual(recommend(last), profile)
                self.assertEqual(recommend(last + 1), following)
                self.assertEqual(required_positions(profile, usable, 0), capacity)
                self.assertEqual(recommend(usable, 0), profile)
                self.assertEqual(recommend(usable + 1, 0), following)

    def test_margin_and_limits(self):
        self.assertEqual(required_positions(0x01, 730), 913)
        self.assertEqual(required_positions(0x11, 365_000), 457_274)
        self.assertEqual(required_positions(0x11, 3_000), 4_774)
        self.assertEqual(required_positions(0x22, 1, 0), 4_194_305)
        self.assertEqual(recommend(900, 10), 0x01)
        self.assertEqual(recommend(900), 0x11)
        self.assertEqual(recommend(900, eligible=[0x21, 0x12]), 0x12)
        self.assertIsNone(recommend(1, eligible=[]))
        self.assertIsNone(recommend(2 ** 384))

    def test_resource_examples(self):
        small_key = [p for p in CANDIDATES if cylor.sizes(p)[0] <= 300]
        self.assertEqual(recommend(250 * 365 * 30, eligible=small_key), 0x21)

        # The no-fit example includes the benchmark's controls and tall trees.
        summary = json.loads(SUMMARY.read_text())
        for name, data in (summary["profiles"] | summary["tall"]).items():
            p = int(name, 16)
            d, b, *_ = cylor.decode_profile(p)
            if cylor.sizes(p)[1] <= 10_000 and required_positions(p, 365_000) <= b ** d:
                self.assertGreater(data["root_generation_s"]["cpu"]["median"], 60, name)

    def test_invalid(self):
        for demand, margin in [(0, 0), (-1, 25), (1.5, 25), (1, -1), (1, 1.5)]:
            with self.assertRaises(ValueError):
                recommend(demand, margin)

    def test_published_tables(self):
        guide = (SECURITY / "DEFAULTS.md").read_text()
        self.maxDiff = None
        self.assertEqual([line for line in guide.splitlines() if line.startswith("|")],
                         "\n".join(tables()).splitlines())


def tables():
    """Derive sizes from v3, costs from the benchmark and spare positions from the rule."""
    profiles = json.loads(SUMMARY.read_text())["profiles"]
    choices, costs, pauses = [], [], []
    for case in EXAMPLES:
        profile = recommend(case.demand)
        name = f"0x{profile:02x}"
        label = f"`{name}`"
        d, b, *_ = cylor.decode_profile(profile)
        key, signature, *_ = cylor.sizes(profile)
        needed = required_positions(profile, case.demand)
        choices.append([case.workload, f"{case.per_day:,}", case.years, label, f"{d} × {b:,}",
                        f"{b**d:,}", f"{needed:,}", f"{b**d - needed:,}", f"{key:,} / {signature:,}"])

        p = profiles[name]
        sign = p["steady_ms"]["ext4"]
        verify = p["verify_ms"]["ext4"]
        last = p["verify_ms"]["last_address"]
        memory = p["memory_kib"]
        costs.append([
            label, " / ".join(num(p[k]["cpu"]["median"]) for k in
                              ("root_generation_s", "first_signature_s", "restart_s")),
            f'{num(sign["cpu"]["median"])} / {num(sign["elapsed"]["median"])}',
            f'{num(verify["early_cpu"]["median"])} / {num(verify["late_cpu"]["median"])}',
            f'{num(last["cpu"]["median"])} ({last["source"]})',
            f'{memory["signer_peak_of_the_run"]["max"]:,} / {memory["verifier_peak"]["max"]:,}',
            f'{p["signer_store_bytes"]["signing"]:,}'])

        bottom = upper = "—"
        if d > 1:
            event, = [e for e in p["pauses"] if e["event"] == "bottom-rollover" and e["source"] == "measured"]
            bottom = f'{b:,} / {num(event["cpu"]["median"])}'
        if d > 2:
            event, = [e for e in p["pauses"] if e["event"].startswith("upper-rollover") and e["source"] == "fixture"]
            upper = f'{b**2:,} / {num(event["cpu"]["median"])}'
        both = (case.demand - 1) // (b**2)
        alone = (case.demand - 1) // b - both
        pauses.append([label, bottom, upper, f"{alone:,} / {both:,}"])

    yield table(["Workload", "Per day", "Years", "Profile", "Depth × width", "Positions", "Needed",
                 "Spare", "Key / signature (B)"], choices)
    yield table(["Profile", "Root / first / restart (s)", "Sign CPU / elapsed (ms)", "Verify early / late (ms)",
                 "Verify last (ms)", "Peak signer / verifier (KiB)", "Store (B)"], costs)
    yield table(["Profile", "Bottom every / pause (s)", "Upper every / pause (s, fixture)",
                 "Bottom only / upper counts"], pauses)


if __name__ == "__main__":
    if sys.argv[1:] == ["--tables"]:
        print("\n\n".join(tables()))
    else:
        unittest.main()
