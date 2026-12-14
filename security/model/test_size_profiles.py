"""Cross-check the sizing calculator against v3, revision 2 and the published defaults."""

from decimal import Decimal
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
import unittest

import cylor
from bench_tables import SECURITY
from history import History
from profile_defaults import CANDIDATES, EXAMPLES
from size_profiles import Limits, Rollover, Workload, benchmark, evaluate, plan, service_benchmark


_, CASES = benchmark()
GENERAL = Workload(100, 3650)


class Sizing(unittest.TestCase):
    def test_every_profile(self):
        plans, _, _ = evaluate(GENERAL, Limits(), CASES)
        self.assertEqual([p.code for p in plans], list(range(256)))
        for p in plans:
            with self.subTest(profile=p.name):
                key, signature, descriptor, xmss = cylor.sizes(p.code)
                h = History(cylor.U32(3) + bytes([p.code]) + bytes(key - 5), b"example")
                self.assertEqual((p.depth, p.width, p.capacity), (h.depth, h.width, h.capacity))
                self.assertEqual((p.key_bytes, p.signature_bytes), (key, signature))
                self.assertEqual((p.package_bytes, p.skip_bytes), (h.package_size, h.skip_size))
                self.assertEqual(p.signer_bytes, 152 + key + (h.depth - 1) * (69 + xmss + descriptor))
                self.assertEqual([r.interval for r in p.rollovers], [h.width**k for k in range(1, h.depth)])
                self.assertEqual(p.needed, GENERAL.demand + GENERAL.extra + p.lost)
                if p.code in CASES:
                    self.assertEqual(p.signer_bytes, CASES[p.code]["layout"]["signer_store_bytes"])

    def test_defaults(self):
        for example in EXAMPLES:
            workload = Workload(example.per_day, example.years * 365)
            plans, _, choice = evaluate(workload, Limits(), CASES)
            self.assertEqual(choice, example.expected)
            self.assertGreaterEqual(plans[choice].budgeted_days, workload.days)
        p = plan(0x11, GENERAL, CASES[0x11])
        self.assertEqual((p.lost, p.needed, p.spare), (1024, 457274, 591302))
        self.assertEqual((p.nominal_days, p.budgeted_days), (10485, 8380))
        self.assertEqual(evaluate(Workload(250, 30 * 365), Limits(key_bytes=300), CASES)[2], 0x21)

    def test_last_day(self):
        for code in range(256):
            for margin in (0, 25, 133):
                with self.subTest(profile=hex(code), margin=margin):
                    p = plan(code, Workload(7, 1, margin), {})
                    last = plan(code, Workload(7, p.budgeted_days, margin), {})
                    beyond = plan(code, Workload(7, p.budgeted_days + 1, margin), {})
                    self.assertGreaterEqual(last.spare, 0)
                    self.assertLess(beyond.spare, 0)
        self.assertEqual(plan(1, Workload(1, 819), {}).spare, 0)
        self.assertEqual(plan(1, Workload(1, 820), {}).spare, -1)

    def test_largest_root(self):
        last = 2**384 - 2**360
        plans, decisions, choice = evaluate(Workload(last, 1, 0), Limits(), CASES)
        self.assertIsNone(choice)
        self.assertEqual((plans[-1].capacity, plans[-1].spare), (2**384, 0))
        self.assertEqual(decisions[-1][0], "fits")
        self.assertTrue(all(d[0] == "rejected" for d in decisions[:-1]))
        self.assertEqual(plan(255, Workload(last + 1, 1, 0), {}).spare, -1)

    def test_limits_include_equality(self):
        p = plan(0x11, GENERAL, CASES[0x11])
        for limit, maximum in (("signature_bytes", 18517), ("key_bytes", 265), ("memory_kib", 18904),
                               ("setup_ms", 5594), ("rollover_ms", 5561)):
            with self.subTest(limit=limit):
                self.assertEqual(p.check(Limits(**{limit: maximum}))[0], "fits")
                self.assertEqual(p.check(Limits(**{limit: maximum - 1}))[0], "rejected")
        # A single slot never rolls over. For a tall tree include both measured ends.
        tall = plan(0x0b, GENERAL, CASES[0x0b])
        self.assertEqual(tall.check(Limits(rollover_ms=0))[0], "fits")
        self.assertEqual((tall.memory_kib, tall.setup_ms), (318196, 5705269))

    def test_round_up_before_applying_limits(self):
        # 5593.492 ms for setup and 11082.401 ms for a rollover both used
        # to round down when the summary stored only three decimal places.
        p = plan(0x12, GENERAL, CASES[0x12])
        self.assertEqual(p.check(Limits(rollover_ms=11082))[0], "rejected")
        self.assertEqual(p.check(Limits(rollover_ms=11083))[0], "fits")
        self.assertIsNone(evaluate(GENERAL, Limits(setup_ms=5593), CASES)[2])
        self.assertEqual(evaluate(GENERAL, Limits(setup_ms=5594), CASES)[2], 0x11)

    def test_only_normal_rollovers_count(self):
        limit = Limits(rollover_ms=12000)
        plans, decisions, choice = evaluate(GENERAL, limit, CASES)
        self.assertEqual(choice, 0x11)
        self.assertEqual(plans[0x20].rollovers[-1], Rollover(262144, 10918, None))
        self.assertEqual(decisions[0x20][0], "fits")
        self.assertEqual(plans[0x20].check(Limits(rollover_ms=10917))[0], "rejected")
        self.assertEqual(plans[0x22].rollovers, (Rollover(2048, 11128, None), Rollover(4194304, None, 33036)))
        self.assertEqual(decisions[0x22][0], "untested")
        self.assertEqual(plans[0x22].check(Limits(rollover_ms=100000))[0], "untested")
        self.assertEqual(decisions[0x23][0], "rejected")  # bottom alone exceeds the limit

    def test_rollover_across_stores(self):
        ext4, = CASES[0x11]["pauses"]
        tmpfs = {**ext4, "store": "tmpfs", "elapsed": {"max": Decimal("5.500")}}
        for events in ([ext4, tmpfs], [tmpfs, ext4]):
            p = plan(0x11, GENERAL, {"pauses": events})
            self.assertEqual(p.check(Limits(rollover_ms=5550))[0], "rejected")
            self.assertEqual(p.rollovers[0].measured_ms, 5561)

    def test_peak_across_stores_and_fixtures(self):
        p = plan(0x01, Workload(2, 365), CASES[0x01])
        self.assertEqual(p.memory_kib, 17832)
        self.assertEqual(p.check(Limits(memory_kib=17644))[0], "rejected")
        self.assertEqual(p.setup_ms, 5640)  # create before history publication
        p = plan(0x21, Workload(250, 30 * 365), CASES[0x21])
        self.assertEqual((p.setup_ms, p.memory_kib), (5729, 20304))
        self.assertEqual(p.check(Limits(setup_ms=5728))[0], "rejected")

    def test_missing_measurements(self):
        cases = CASES.copy()
        cases[0x11] = {**cases[0x11], "sizing_peaks": {"setup_ms": None}}
        _, decisions, choice = evaluate(GENERAL, Limits(setup_ms=12000), cases)
        self.assertEqual(choice, 0x12)
        self.assertEqual(decisions[0x11][0], "untested")
        p = plan(0x11, GENERAL, {})
        for limit in (Limits(memory_kib=20000), Limits(setup_ms=12000), Limits(rollover_ms=7000)):
            self.assertEqual(p.check(limit)[0], "untested")
        self.assertEqual(p.check(Limits())[0], "fits")

    def test_no_match(self):
        _, decisions, choice = evaluate(GENERAL, Limits(signature_bytes=10000, setup_ms=60000), CASES)
        self.assertIsNone(choice)
        self.assertFalse(any(d[0] == "fits" for d in decisions))
        self.assertEqual(decisions[0x0b][0], "rejected")
        self.assertEqual(decisions[0x0c][0], "untested")
        _, decisions, choice = evaluate(GENERAL, Limits(signature_bytes=9160), CASES)
        self.assertIsNone(choice)
        self.assertTrue(all(d[0] == "rejected" for d in decisions))


class ServiceSizing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = service_benchmark()

    def test_reject_incompatible_batches(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "sizing").mkdir()
            machine = {"cpu": "first", "drive": "one", "postgres": {"shared_buffers": "128MB"}}
            (root / "summary.json").write_text(json.dumps({"machine": machine}))
            for field in machine:
                changed = {**machine, field: "different"}
                (root / "sizing/summary.json").write_text(json.dumps({"machine": changed}))
                with self.assertRaisesRegex(SystemExit, "incompatible PostgreSQL benchmark batches: " + field):
                    service_benchmark(root)

    def test_same_arithmetic_and_defaults(self):
        self.assertEqual(sorted(self.cases), list(CANDIDATES))
        plans, _, _ = evaluate(GENERAL, Limits(), self.cases, service=True)
        local, _, _ = evaluate(GENERAL, Limits(), CASES)
        for p, ref in zip(plans, local):
            for field in ("capacity", "lost", "needed", "nominal_days", "budgeted_days",
                          "key_bytes", "signature_bytes", "package_bytes", "skip_bytes"):
                self.assertEqual(getattr(p, field), getattr(ref, field), (p.name, field))
            self.assertIsNone(p.signer_bytes)
            self.assertTrue(all(r.fixture_ms is None for r in p.rollovers))
        for example in EXAMPLES:
            w = Workload(example.per_day, example.years * 365)
            self.assertEqual(evaluate(w, Limits(), self.cases, service=True)[2], example.expected)

    def test_against_recorded_cases(self):
        # Independently subtract waits and apply the uncertainty cutoff in decimal ms.
        def elapsed(raw, name):
            return {i: wall - raw[name + "_wait_ms"][i] for i, wall in enumerate(raw[name + "_ms"])
                    if raw[name + "_doubt_ms"].get(str(i), 0) * 100 <= wall}

        def peak(samples):
            return ceil(max(samples)) if samples else None

        root = SECURITY / "bench/postgres"
        for code, data in self.cases.items():
            p = plan(code, GENERAL, data, service=True)
            with self.subTest(profile=p.name):
                def recorded(kind):
                    path, = (file for file in root.glob(f"**/cases/{kind}-{p.name}.*.json")
                             if not file.name.endswith(".partial.json"))
                    return json.loads(path.read_text(), parse_float=Decimal)

                sign, history = recorded("sign"), recorded("history")
                run = sign["run"]
                points = [v for part in (sign, run) for v in part["snapshots"].values()]
                self.assertEqual(p.memory_kib, max(v["service"]["peak_kib"] for v in points))
                for process, value in data["memory_kib"].items():
                    if process != "service":
                        self.assertEqual(value, max(v["postgres"][process]["peak_kib"] for v in points
                                                    if process in v["postgres"]))
                self.assertEqual(p.backend_kib, data["memory_kib"]["backend"])
                self.assertEqual(p.setup_ms, peak([v for case in (sign, history)
                                                   for v in elapsed(case, "create").values()]))
                self.assertEqual(p.first_ms, peak(elapsed(sign, "first").values()))
                start, recover, reply = (elapsed(sign, name) for name in ("serve", "recover", "restart"))
                self.assertEqual(p.restart_ms, peak([start[k] + recover[k] + reply[k]
                                                    for k in start.keys() & recover.keys() & reply.keys()]))
                samples = elapsed(run, "sign")
                bottom = [v for i, v in samples.items() if (i + 1) % p.width == 0]
                steady = [v for i, v in samples.items() if (i + 1) % 1024 != 0]
                self.assertLessEqual(abs(p.steady_ms - median(steady)), Decimal("0.0005"))
                if p.rollovers:
                    self.assertEqual(p.rollovers[0].measured_ms, peak(bottom))
                    self.assertTrue(all(r.measured_ms is None for r in p.rollovers[1:]))
                db = data["database_bytes"]
                self.assertEqual(db["empty"], sign["empty_bytes"]["database"])
                self.assertEqual(db["root"], run["snapshots"]["0"]["bytes"]["database"])
                self.assertEqual(db["database_start"], run["snapshots"]["1"]["bytes"]["database"])
                n = history["facts"]["records"]
                self.assertEqual(data["history"]["records"], n)
                before, after = (history["snapshots"][str(k)]["bytes"] for k in (0, n))
                pub = data["history"]["bytes"]["publisher"]
                for field, metric in (("database", "database_per_item"), ("wal_position", "wal_per_item")):
                    self.assertEqual(pub[metric], round(Decimal(after[field] - before[field]) / n, 2))

    def test_service_limits(self):
        p = plan(0x11, GENERAL, self.cases[0x11], service=True)
        for limit, cap in (("signature_bytes", 18517), ("key_bytes", 265), ("memory_kib", 21464),
                           ("backend_kib", 26800), ("setup_ms", 5660), ("restart_ms", 10990),
                           ("rollover_ms", 5564)):
            with self.subTest(limit=limit):
                self.assertEqual(p.check(Limits(**{limit: cap}))[0], "fits")
                self.assertEqual(p.check(Limits(**{limit: cap - 1}))[0], "rejected")
        self.assertEqual((p.first_ms, p.steady_ms), (5587, Decimal("22.235")))
        self.assertIsNone(evaluate(GENERAL, Limits(memory_kib=19000), self.cases, service=True)[2])

    def test_missing_measurements_before_ranking(self):
        cases = self.cases.copy()
        cases[0x11] = {**cases[0x11], "memory_kib": {"service": 21464}}
        _, decisions, choice = evaluate(GENERAL, Limits(backend_kib=100000), cases, service=True)
        self.assertEqual(decisions[0x11], ("untested", "backend KiB"))
        self.assertEqual(choice, 0x12)
        unmeasured = plan(0x0b, GENERAL, {}, service=True)
        for cap in (Limits(memory_kib=1000000), Limits(backend_kib=1000000), Limits(setup_ms=10000000),
                    Limits(restart_ms=10000000)):
            self.assertEqual(unmeasured.check(cap)[0], "untested")
        self.assertEqual(unmeasured.check(Limits(rollover_ms=0))[0], "fits")
        missing = plan(0x11, GENERAL, {**cases[0x11], "restart_through_reply_s": {"n": 0, "max": None}},
                       service=True)
        self.assertEqual(missing.check(Limits(restart_ms=100000)), ("untested", "restart ms"))
        for code in (0x21, 0x22, 0x23):
            p = plan(code, GENERAL, self.cases[code], service=True)
            self.assertEqual(p.check(Limits(rollover_ms=100000))[0], "untested")
            self.assertEqual(p.check(Limits(rollover_ms=1))[0], "rejected")


class Command(unittest.TestCase):
    def run_cli(self, args, expected=0):
        run = subprocess.run([sys.executable, "-B", "security/model/size_profiles.py", *args.split()],
                             cwd=SECURITY.parent, capture_output=True, text=True)
        self.assertEqual(run.returncode, expected, run.stderr)
        self.assertNotIn("Traceback", run.stderr)
        return run.stdout

    def test_shared_root(self):
        out = self.run_cli("--per-day 100 --years 10 --margin-percent 25")
        for text in ("365,000 signatures", "Reserve 91,250", "Recommended default 0x11 (17)",
                     "457,274 needed", "591,302 spare", "6,758,705,000 B", "6,799,585,000 B in packages",
                     "26,280,000 B in skip entries", "72 B/skipped record", "5,561 ms"):
            self.assertIn(text, out)

    def test_service_is_separate(self):
        out = self.run_cli("--per-day 100 --years 10 --max-memory-kib 19000")
        self.assertIn("Recommended default 0x11", out)
        self.assertIn("Resource limits apply only to this store", out)
        service = json.loads((SECURITY / "bench/postgres/summary.json").read_text())
        peak = service["profiles"]["0x11"]["memory_kib"]["service"]
        self.assertGreater(peak, 19000)
        self.assertIn(f"{peak:,} KiB", (SECURITY / "SIZING.md").read_text())
        service = self.run_cli("--service --per-day 100 --years 10 --max-memory-kib 19000 --profile 0x0b")
        self.assertIn("No confirmed fit.", service)
        self.assertIn("service KiB 21,464 > 19,000", service)
        self.assertIn("0x0b (11)  untested", service)
        self.assertNotIn("signer image", service)
        self.assertNotIn("fixture", service)

    def test_service_backend_only(self):
        args = "--service --per-day 100 --years 10 --max-memory-kib 21464 --max-backend-kib"
        out = self.run_cli(f"{args} 26800")
        for text in ("Recommended default 0x11", "PostgreSQL backend 26,800 KiB", "591,302 spare",
                     "restart through reply 10,990 ms", "6,799,585,000 B in packages", "26,280,000 B in skip entries",
                     "primary 29,656", "checkpointer 5,848", "after first signature 8,238,771 B", "4,096 records",
                     "database growth 21,188.00 B", "WAL generated 21,552.58 B",
                     "before packed storage", "archive reopen 2,145,592"):
            self.assertIn(text, out)
        out = self.run_cli(f"{args} 26799")
        self.assertNotIn("Recommended default 0x11", out)
        self.assertIn("backend KiB 26,800 > 26,799", out)
        args = "--service --per-day 250 --years 30 --max-memory-kib 23000 --max-backend-kib"
        self.assertIn("Recommended default 0x12", self.run_cli(f"{args} 27736"))
        self.assertIn("Recommended default 0x21", self.run_cli(f"{args} 27735"))

    def test_service_times(self):
        args = "--service --per-day 100 --years 10 --max-setup-ms 5660 --max-rollover-ms 5564"
        self.assertIn("Recommended default 0x11", self.run_cli(f"{args} --max-restart-ms 10990"))
        self.assertIn("restart ms 10,990 > 10,989", self.run_cli(f"{args} --max-restart-ms 10989"))
        out = self.run_cli("--service --per-day 10000 --years 10 --max-rollover-ms 100000 --profile 0x21")
        self.assertIn("No confirmed fit.", out)
        self.assertIn("0x21 (33)  untested  rollover at 1,048,576 (ms)", out)
        self.assertIn("Rollover every 1,048,576 positions  ? ms", out)

    def test_boundaries_and_limits(self):
        self.assertIn("Recommended default 0x01", self.run_cli("--per-day 1 --days 819"))
        self.assertIn("Recommended default 0x11", self.run_cli("--per-day 1 --days 820"))
        self.assertIn("Recommended default 0x01", self.run_cli("--per-day 1 --days 820 --margin-percent 0"))
        args = "--per-day 250 --years 30"
        self.assertIn("Recommended default 0x12", self.run_cli(args))
        for limit in ("--max-key-bytes 300", "--max-setup-ms 6000"):
            self.assertIn("Recommended default 0x21", self.run_cli(f"{args} {limit}"))
        out = self.run_cli(f"{args} --max-rollover-ms 6000 --profile 0x21 --profile 18")
        self.assertIn("0x21 (33)  untested", out)
        self.assertIn("? ms (fixture 16,430 ms)", out)
        self.assertIn("0x12 (18)  rejected", out)
        self.assertNotIn("Recommended default", out)

    def test_no_fit(self):
        args = "--per-day 100 --years 10"
        self.assertIn("No confirmed fit.", self.run_cli(f"{args} --max-memory-kib 18903"))
        self.assertIn("Recommended default 0x11", self.run_cli(f"{args} --max-memory-kib 18904"))
        out = self.run_cli(f"{args} --max-signature-bytes 10000 --max-setup-ms 60000")
        self.assertIn("0 fit    5 untested    251 rejected", out)
        self.assertIn("No profile fits.", self.run_cli(f"{args} --max-signature-bytes 9160"))

    def test_all(self):
        out = self.run_cli(f"--per-day {2**384} --days 1 --margin-percent 0 --all")
        self.assertIn("No profile fits.", out)
        self.assertEqual(out.count("Lifetime in full days"), 256)
        self.assertIn(f"{2**384:,} positions", out)
        self.assertIn(f"{2**360:,} positions  ? ms", out)
        self.assertIn(f"{128 * 2**384:,} B in skip entries", out)

    def test_invalid(self):
        for args in ("--per-day 0 --days 1", "--per-day 10", "--years 10", "--per-day 1 --years 0",
                     "--per-day 2.5 --years 1", "--per-day 1 --days -5", "--per-day 1 --days 1 --years 1"):
            self.run_cli(args, 2)
        for args in ("--margin-percent -1", "--margin-percent 2.5", "--max-memory-kib -1",
                     "--max-backend-kib 0", "--max-restart-ms 0", "--service --max-backend-kib -1",
                     "--service --max-restart-ms 1.5",
                     "--max-signature-bytes nan", "--max-setup-ms 1e9", "--max-rollover-ms -1",
                     "--profile 256", "--profile 0xGG", "--profile 0x11 --all"):
            self.run_cli(f"--per-day 1 --days 1 {args}", 2)


if __name__ == "__main__":
    unittest.main()
