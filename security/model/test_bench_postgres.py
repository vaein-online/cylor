"""Check PostgreSQL benchmark accounting without a server or timing thresholds."""
import json
import os
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import bench_postgres as driver
import bench_postgres_report as report
import bench_postgres_trees as trees


class PairedRuns(unittest.TestCase):
    def test_archive_switch_pairs(self):
        def arm(walls, doubts):
            return {"runs": [{"to_archive": dict(switch_ms=[w], switch_wait_ms=[5],
                                                 switch_cpu_ms=[w / 2], switch_backend_cpu_ms=[3],
                                                 switch_doubt_ms={"0": d})}
                             for w, d in zip(walls, doubts)]}

        r = {"baseline": arm([100, 200, 300], [1, 3, 0]), "packed": arm([60, 80, 110], [0, 0, 2])}
        self.assertEqual(report.switch_costs(r, "to_archive"),
                         ["100 / 40.0", "3.00 / 3.00", 1, "95.0 / 55.0", "200 / 80.0"])
        r["packed"]["runs"][0]["to_archive"]["switch_doubt_ms"] = {"0": 1}
        self.assertEqual(report.switch_costs(r, "to_archive")[2:4], [0, "-"])

    def test_archive_comparison(self):
        path = report.ROOT / "archives/history-0x01.json"
        for problem in ("reader", "binary", "count", "clock", "memory"):
            with self.subTest(problem=problem), self.assertRaises(SystemExit):
                r = json.loads(path.read_text())
                run = r["packed"]["runs"][0]
                if problem == "reader":
                    run["reader"] = 3
                elif problem == "binary":
                    hashes = r["environment"]["binary_sha256"]
                    hashes["packed"] = hashes["baseline"]
                elif problem == "count":
                    r["facts"]["verified"] -= 1
                elif problem == "clock":
                    run["to_compact"]["switch_backend_cpu_ms"].pop()
                else:
                    run["to_archive"]["after"]["service"]["peak_kib"] = 0
                report.validate_archive(r, r["case"])

    def test_archive_output_dirs(self):
        output = report.archives.output_dir
        self.assertEqual(output(report.archives.BASE, None), driver.DEFAULT / "archives/results")
        self.assertEqual(output(report.archives.PACKED_BASE, None), driver.DEFAULT / "loads")
        self.assertEqual(output(report.archives.AUDIT_BASE, None), driver.DEFAULT / "audits")
        for baseline in (report.archives.BASE, report.archives.PACKED_BASE, report.archives.AUDIT_BASE):
            self.assertEqual(output(baseline, Path("custom")), Path("custom"))

    def test_load_baseline(self):
        r = json.loads((report.ROOT / "loads/large-0x01.json").read_text())
        baseline = report.archives.PACKED_BASE
        report.validate_archive(r, r["case"], baseline)
        with self.assertRaises(SystemExit):
            report.validate_archive(r, r["case"])
        r["environment"]["commit"] = baseline
        with self.assertRaises(SystemExit):
            report.validate_archive(r, r["case"], baseline)

    def test_archive_phases(self):
        path = report.ROOT / "loads/phases.json"
        for problem in ("baseline", "charge", "batch", "missing", "split", "memory"):
            with self.subTest(problem=problem), self.assertRaises(SystemExit):
                r = json.loads(path.read_text())
                if problem == "baseline":
                    r["environment"]["baseline"] = report.archives.BASE
                elif problem == "charge":
                    r["facts"]["charge"] -= 1
                elif problem == "batch":
                    r["packed"]["samples"][1]["n"] = 16
                elif problem == "missing":
                    r["packed"]["samples"].pop()
                elif problem == "split":
                    r["split"]["samples"].pop(2)
                else:
                    r["baseline"]["samples"][1]["peak_kib"] = 0
                report.phase_table(r)

    def test_audit_stages(self):
        path = report.ROOT / "audits"
        timed = json.loads((path / "large-0x01.json").read_text())["environment"]
        raw = (path / "phases.json").read_text()
        report.audit_phase_table(json.loads(raw), timed)
        for problem in ("build", "revision", "count", "packing", "readback", "rss", "backend"):
            with self.subTest(problem=problem), self.assertRaises(SystemExit):
                r = json.loads(raw)
                last = r["packed"]["receives"][-1]
                if problem == "build":
                    r["environment"]["binary_sha256"]["packed"] = timed["binary_sha256"]["packed"]
                elif problem == "revision":
                    r["environment"]["commit"] = "0" * 40
                elif problem == "count":
                    r["baseline"]["receives"].pop()
                elif problem == "packing":
                    del r["baseline"]["receives"][0]["stages"]["decoded"]
                elif problem == "readback":
                    del last["stages"]["readback"]
                elif problem == "rss":
                    last["stages"]["verified"]["peak_kib"] = 0
                else:
                    last["after"]["backend"]["rss_kib"] = 0
                report.audit_phase_table(r, timed)

    def test_physical_cores(self):
        siblings = {c: {c, c ^ 1} for c in range(12)}
        self.assertEqual(trees.placement(siblings, set(), None, None),
                         ([0, 2, 4, 6], 8, {10, 11}))
        self.assertEqual(trees.placement(siblings, set(), [9, 7, 3, 11], 1),
                         ([9, 7, 3, 11], 1, {4, 5}))
        for service, pg in [([0, 1, 2, 3], 4), ([0, 2, 4, 6], 7)]:
            with self.assertRaises(ValueError):
                trees.placement(siblings, set(), service, pg)
        with self.assertRaises(ValueError):
            trees.placement({c: {c} for c in range(5)}, set(), None, None)

    def test_snapshot_survives_rebuild(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)
            for name in (*trees.EXECUTABLES, "cylorBench"):
                (source / name).write_text("original")
            with (patch.object(trees, "DEFAULT", source), patch.object(trees, "BIN", source),
                  patch.object(trees.ref, "BIN", source)):
                with trees.snapshot():
                    for name in trees.EXECUTABLES:
                        (source / name).write_text("rebuilt")
                        self.assertEqual((trees.ref.BIN / name).read_text(), "original")
                    self.assertFalse((trees.ref.BIN / "cylorBench").exists())
                self.assertEqual(trees.ref.BIN, source)


class Session(unittest.TestCase):
    def test_failure_before_listening(self):
        pg = SimpleNamespace(base=".", conninfo=lambda role: "")

        def stopped(service, out, mode):
            service.proc.wait(timeout=5)  # already reaped when cleanup begins
            service.reply()

        with (patch.object(driver, "SERVICE", sys.executable),
              patch.object(driver.ref, "CPU", min(os.sched_getaffinity(0))),
              patch.object(driver.Service, "start", stopped),
              self.assertRaisesRegex(driver.ref.Stopped, "startup failed"),
              driver.session(pg, "raise SystemExit('startup failed')", {}, "-c")):
            self.fail("service started")


class Accounting(unittest.TestCase):
    def setUp(self):
        self.series = {"x_ms": [100, 200, 300], "x_cpu_ms": [10, 50, 20],
                       "x_backend_cpu_ms": [2, 7, 4], "x_wait_ms": [5, 80, 15],
                       "x_backend_wait_ms": [1, 12, 3], "x_doubt_ms": {"1": 3, "2": 3}}

    def test_paired_clocks_and_cutoff(self):
        t = report.timings(self.series, "x")
        self.assertEqual(t["left_out_in_doubt"], 1)
        self.assertEqual(t["cpu"]["median"], 15)
        self.assertEqual(t["backend_cpu"]["median"], 3)
        self.assertEqual(t["elapsed"]["median"], 190)
        self.assertEqual(t["blocked"]["median"], 175)
        self.assertEqual(t["waiting_share"], 0.05)
        self.assertIsNone(report.timings(self.series, "x", [1])["elapsed"]["median"])

    def test_restart_requires_every_step_of_the_same_key(self):
        other = dict(self.series, x_doubt_ms={"0": 2})
        t = report.restart([(self.series, "x"), (other, "x")])
        self.assertEqual((t["n"], t["median"]), (1, 0.57))

    def test_microseconds_survive_scaling_and_restart(self):
        a = dict(self.series, x_ms=[100.001, 200, 300], x_doubt_ms={"1": 4, "2": 4})
        b = dict(self.series, x_ms=[100, 200, 300.004], x_doubt_ms={"1": 4})
        self.assertEqual(report.timings(a, "x", scale=1000)["elapsed"]["max"], 0.095001)
        steps = [(a, "x"), (b, "x"), (self.series, "x")]
        self.assertEqual(report.restart(steps)["max"], 0.285001)
        a["x_doubt_ms"]["0"] = 2
        self.assertIsNone(report.restart(steps)["max"])

    def test_overlap_uses_only_jointly_accepted_positions(self):
        other = dict(self.series, x_doubt_ms={"0": 2}, x_ms=[100, 200, 400])
        self.assertEqual(report.matched(self.series, other, "x", range(3)), [1, "285", "385"])
        self.assertEqual(report.matched(self.series, other, "x", range(2)), [0, "-", "-"])

    def test_complete_history(self):
        part = dict(self.series, snapshots={})
        self.assertIsNone(report.history_series(part, "x", 3, range(3))["whole_history_s"])
        part["x_doubt_ms"] = {}
        t = report.history_series(part, "x", 3, [1, 2])
        self.assertEqual(t["per_record"]["cpu"]["n"], 2)
        self.assertEqual(t["whole_history_s"], {"cpu": 0.08, "elapsed": 0.5})

    def test_independent_disk_and_wal_deltas(self):
        def point(db, wal):
            return {"bytes": {"database": db, "wal_position": wal, "relations": {"data": db}}}

        p = {"snapshots": {"0": point(0, 0), "1": point(100, 50), "5": point(92, 78)}}
        result = report.growth(p, 5, start=1)
        self.assertEqual(result["database_per_item"], -2)
        self.assertEqual(result["wal_per_item"], 7)
        self.assertEqual(result["relation_growth"], {"data": -8})

    def test_missing_backend_sample(self):
        self.series["x_backend_wait_ms"].pop()
        with self.assertRaises(SystemExit):
            report.check_series(self.series, "x", 3, backend=True)

    def test_tree_build_pairs(self):
        path = report.ROOT / "trees/sign-0x11.json"
        run = json.loads(path.read_text())
        steps = run["parallel"]["keys"][1]["samples"]
        # Phases from one restart must stay together. Service CPU can exceed wall.
        for sample, elapsed in zip(steps[-3:], [250, 25, 200]):
            sample.update(wall_ms=elapsed, cpu_ms=2 * elapsed)
        restart = report.tree_samples(run, run["case"])["parallel"]["restart"][0]
        self.assertEqual((restart["wall_ms"], restart["cpu_ms"]), (475, 950))
        steps.pop()
        with self.assertRaisesRegex(SystemExit, "incomplete"):
            report.tree_samples(run, run["case"])

    def test_tree_build_evidence(self):
        path = report.ROOT / "trees/sign-0x22.json"
        for problem in ("transcript", "certificate", "durability", "count"):
            with self.subTest(problem=problem), self.assertRaises(SystemExit):
                run = json.loads(path.read_text())
                key = run["parallel"]["keys"][0]
                if problem == "transcript":
                    key["key_and_signatures_sha512"] = "0" * 128
                elif problem == "certificate":
                    key["samples"][1]["certificates_sha512"] = "0" * 128
                elif problem == "durability":
                    run["parallel"]["postgres"]["fsync"] = "off"
                else:
                    key["offline_verified"] -= 1
                report.tree_samples(run, run["case"])

    def test_missing_peak_or_restart_snapshot(self):
        r = report.load(report.ROOT)["sign-0x11"]
        del r["run"]["snapshots"]["512"]["postgres"]["backend"]
        with self.assertRaisesRegex(SystemExit, "missing signing peak"):
            report.validate(r, "sign-0x11")
        del r["snapshots"]["2"]
        with self.assertRaisesRegex(SystemExit, "incomplete signing snapshots"):
            report.validate(r, "sign-0x11")

    def test_each_service_case_has_the_same_workload(self):
        cases = report.load(report.EXTRA)
        r = cases["sign-0x23"]
        env = r["environment"]
        for mapping, field, changed in ((env["payload"], "context_bytes", 4096),
                                        (env, "workers", "two clients"),
                                        (r["facts"], "document_bytes", 1024),
                                        (r["facts"], "application_bytes", 77)):
            with self.subTest(field=field), patch.dict(mapping, {field: changed}):
                with self.assertRaisesRegex(SystemExit, "inconsistent CPU or workload for sign-0x23"):
                    report.summary(cases, driver.SIZING)

    def test_reject_incomplete_and_mixed_runs(self):
        cases = {r["case"]: r for path in (report.ROOT / "cases").glob("*.json")
                 if not path.name.endswith(".partial.json") for r in [json.loads(path.read_text())]}
        with self.assertRaises(SystemExit):
            report.summary({name: r for name, r in cases.items() if name != "sign-0x01"})
        r = cases["history-0x11"]
        r["environment"]["store"]["postgres"]["fsync"] = "off"
        with self.assertRaises(SystemExit):
            report.summary(cases)
        r["environment"]["store"]["postgres"]["fsync"] = "on"
        r["archive"]["snapshots"]["4096"]["bytes"]["retained"] -= 1
        with self.assertRaisesRegex(SystemExit, "wrong database counts"):
            report.validate(r, "history-0x11")
        r["archive"]["snapshots"]["4096"]["bytes"]["retained"] += 1
        r["facts"]["offline_verified"] -= 1
        with self.assertRaisesRegex(SystemExit, "incomplete history"):
            report.validate(r, "history-0x11")


if __name__ == "__main__":
    unittest.main()
