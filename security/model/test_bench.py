"""The benchmark's one fixture moves a disposable store forward and nowhere else.

    make -C security bench-check

`jump` in bench_reference.py edits the durable counter of a closed store.
These tests give it every move it has to refuse, check that a refusal
leaves the store byte for byte as it was, and check with the Python model
where the reference signs after a move it accepts.

`Doubt` checks the rule that keeps a timing nobody can vouch for out of
every figure, and `OneSet` the rule that a published set is one machine,
one commit and one build: they need no store and no key.
"""
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import bench_reference as bench
import bench_report
import bench_pauses
import bench_tall
import cylor
from bench_reference import Root, jump


class Jump(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        bench.CPU = max(os.sched_getaffinity(0))
        cls.stores = tempfile.TemporaryDirectory()
        bench.STORE = Path(cls.stores.name)

    @classmethod
    def tearDownClass(cls):
        cls.stores.cleanup()

    def signed(self, profile):
        """A closed store whose key has signed once."""
        root = Root(profile)
        self.addCleanup(root.discard)
        root.create()
        root.open()
        root.plain(b"first")
        root.close()
        return root

    def refused(self, root, keep, counter, error=AssertionError):
        before = (root.path / "current").read_bytes()
        with self.assertRaises(error):
            jump(root, keep, counter)
        self.assertEqual((root.path / "current").read_bytes(), before)
        self.assertFalse((root.path / "pending").exists())

    def address(self, root, document):
        """Sign in a new process and return the address the Python model verifies."""
        root.open()
        signature, _ = root.plain(document)
        root.close()
        return cylor.verify(root.key, bench.CONTEXT, document, signature)

    def test_forward_only(self):
        root = self.signed(0x10)                # the store stands at 0/1
        self.refused(root, 1, 0)                # back inside the active slot
        self.refused(root, 0, 0)                # onto the active slot, which would issue it twice
        self.refused(root, 2, 5)                # more slots than are active
        self.refused(root, 1, 513)              # past the end of a slot
        self.assertEqual(jump(root, 1, 500), {"from": "0/1", "to": "0/500", "skipped_positions": 499,
                                              "skipped_slot_setups": 0})
        self.assertEqual(self.address(root, b"after the jump"), (0, 500))
        self.refused(root, 1, 500)              # the position just used
        # Leaving the active slot burns what is left of it: 501 to 511.
        self.assertEqual(jump(root, 0, 1), {"from": "0/501", "to": "1", "skipped_positions": 11,
                                            "skipped_slot_setups": 0})
        self.assertEqual(self.address(root, b"in the next slot"), (1, 0))
        self.refused(root, 0, 1)                # onto the slot that is now active

    def test_open_store(self):
        root = self.signed(0x00)
        root.open()
        self.refused(root, 0, 9)                # the driver knows its own session
        other = copy.copy(root)
        other.session = None
        self.refused(other, 0, 9, BlockingIOError)      # and the reference holds the store's lock
        root.close()
        self.assertEqual(jump(root, 0, 512)["to"], "512")
        root.open()
        self.assertEqual(root.plain(b"one too many")[0], "exhausted")
        root.close()
        self.refused(root, 0, 511)              # back from the end


class Doubt(unittest.TestCase):
    """A sample in doubt stays in the record and out of every figure."""

    series = {"x_ms": [5.0, 6.0, 7.0, 400.0], "x_cpu_ms": [4.0, 5.0, 6.0, 390.0],
              "x_wait_ms": [0.5, 0.5, 0.5, 2.0], "x_doubt_ms": {"1": 0.5, "3": 3.0}}

    def test_one_percent_of_the_wall_time(self):
        # 0.5 ms spoil a request of 6 ms. 3 ms leave one of 400 ms untouched.
        self.assertEqual(bench_report.sure(self.series, "x"), [0, 2, 3])
        self.assertEqual(bench.trusted(self.series, "x"), [4.0, 6.0, 390.0])
        self.assertEqual(bench.trusted(self.series, "x", part="elapsed"), [4.5, 6.5, 398.0])
        timing = bench_report.timing(self.series, "x", [0, 1, 2])
        self.assertEqual((timing["cpu"]["n"], timing["cpu"]["median"], timing["left_out_in_doubt"]), (2, 5.0, 1))

    def test_single_samples(self):
        one = {"first_ms": 5000.0, "first_cpu_ms": 4990.0, "first_wait_ms": 1.0, "first_doubt_ms": 60.0}
        self.assertIsNone(bench_report.single(one, "first"))
        self.assertEqual(bench.trusted(one, "first"), [])
        one["first_doubt_ms"] = 4.0
        self.assertEqual(bench_report.single(one, "first"), 4990.0)
        block = {"create": {"ms": 5000.0, "cpu_ms": 4990.0, "wait_ms": 1.0, "doubt_ms": 0.0}}
        self.assertEqual(bench_report.each([(block, "create.")], 1000)["cpu"]["median"], 4.99)

    def test_nothing_left(self):
        gone = dict(self.series, x_doubt_ms={str(i): 9.0 for i in range(3)})
        self.assertEqual(bench_report.stats([])["median"], None)
        with self.assertRaises(SystemExit):
            bench_report.samples(gone, "x", [0, 1, 2])
        with self.assertRaises(SystemExit):
            bench_report.each([(gone, "x")][:0] + [({"y_ms": 1.0, "y_cpu_ms": 1.0, "y_wait_ms": 0, "y_doubt_ms": 1.0}, "y")])


class TreeOptions(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((bench.DATA / "pauses.json").read_text())

    def test_fixed_binaries(self):
        original = bench.BIN
        with tempfile.TemporaryDirectory() as tmp:
            try:
                bench.BIN = directory = Path(tmp)
                for exe in ("cylorRef", "benchPauses"):
                    (directory / exe).write_text("first")
                with bench_pauses.snapshot(directory):
                    (directory / "cylorRef").write_text("rebuilt")
                    self.assertEqual((bench.BIN / "cylorRef").read_text(), "first")
                self.assertEqual(bench.BIN, directory)
            finally:
                bench.BIN = original

    def test_missing_mode(self):
        self.data["runs"].pop()
        with self.assertRaises(AssertionError):
            bench_report.tree_options(self.data)

    def test_different_signature(self):
        self.data["runs"][0]["facts"]["transcript_sha512"] = "0" * 128
        with self.assertRaisesRegex(AssertionError, "replay differs"):
            bench_report.tree_options(self.data)

    def test_missing_evidence(self):
        for run in self.data["runs"]:
            run["facts"]["model_verified"] = 0
        with self.assertRaises(AssertionError):
            bench_report.tree_options(self.data)
        self.setUp()
        for run in self.data["runs"]:
            del run["facts"]["transcript_sha512"]
        with self.assertRaises(AssertionError):
            bench_report.tree_options(self.data)

    def test_all_far_modes(self):
        raw = json.loads((bench.DATA / "upper.json").read_text())
        cases = bench_report.upper_rollovers(raw)["cases"]
        self.assertEqual([(c["profile"], c["upper_levels"]) for c in cases],
                         [("0x21", 1), ("0x22", 1), ("0x23", 1), ("0x30", 1), ("0x30", 2)])
        raw["runs"].pop()
        with self.assertRaises(AssertionError):
            bench_report.upper_rollovers(raw)

    def test_cold_upper_is_a_fixture(self):
        data = bench_report.tree_options(self.data)
        for mode in data["profiles"]["0x20"].values():
            self.assertNotIn("upper", mode["wall_ms"])
            self.assertIn("upper", mode["fixture"]["wall_ms"])
            self.assertEqual(mode["fixture"]["source"], "fixture")


class Checkpoints(unittest.TestCase):
    def test_signing_fit_counts_from_nearest_checkpoint(self):
        record = json.loads((bench_report.CASES / "sign-0x00.ext4.json").read_text())
        run = record["run"]
        run["sign_cpu_ms"] = [3 + .004 * (31 - j % 32) for j in run["verified_ordinals"][1:]]
        profile = bench_report.signing(0, {"ext4": record}, None)
        fit = profile["steady_ms"]["ext4"]["cpu_fit"]
        self.assertEqual((fit["base_ms"], fit["per_link_us"]), (3, 4))

    def test_rebuild(self):
        times = [ms * 1_000_000 for ms in (3, 1, 2, 4, 9)]
        for profile in range(256):
            d, b = cylor.decode_profile(profile)[:2]
            result = bench_report.checkpoints(bench.layout(profile), times)
            self.assertEqual(result["points_per_slot"] * 32, b)
            self.assertEqual(result["bytes_per_slot"], 2 * b)
            self.assertEqual(result["full_path_bytes"], 2 * b * d)
            self.assertEqual(result["rebuild_bottom_ms"]["median"], 3)
        with self.assertRaises(SystemExit):
            bench_report.checkpoints(bench.layout(0), times[:4])


class SizingPeaks(unittest.TestCase):
    def test_pre_jump_setup_and_restarted_peak(self):
        def create(ms):
            return {"ms": ms, "cpu_ms": ms, "wait_ms": 0}

        plain = {"parameters": {"profile": 0x21}, "keys": [{
            "create": create(5000), "first_ms": 15000, "first_cpu_ms": 15000, "first_wait_ms": 0,
            "first_signer": {"peak_kib": 19000}, "signer": {"peak_kib": 20000}}]}
        far = {"parameters": {"profile": 0x21}, "last": {"create": create(5100)}, "upper": []}
        peaks = bench_report.sizing_peaks({"sign-0x21": {"ext4": plain}, "far-0x21": {"ext4": far}}, 0x21)
        self.assertEqual((peaks["setup_ms"], peaks["signer_kib"]), (5100, 20000))


class TallTrees(unittest.TestCase):
    """Keep the comparison replayable even when both modes agree on bad data."""

    def setUp(self):
        self.runs = bench_tall.read(bench.DATA / "tall")
        self.parallel = self.runs[0x07]["parallel"]

    def test_missing_mode(self):
        del self.runs[0x0b]["serial"]
        with self.assertRaises(AssertionError):
            bench_tall.check(self.runs)

    def test_different_bytes(self):
        for field in ("key", "first", "restart"):
            with self.subTest(field=field):
                pair = copy.deepcopy(self.runs[0x07])
                run = pair["parallel"]
                if field == "key":
                    run["key"] = "00" * len(bytes.fromhex(run["key"]))
                else:
                    run["samples"][field]["signature"] = "00"
                with self.assertRaisesRegex(AssertionError, field):
                    bench_tall.compare(**pair)

    def test_both_replay_first_signature_after_restart(self):
        for run in self.runs[0x0b].values():
            samples = run["samples"]
            samples["restart"]["signature"] = samples["first"]["signature"]
        with self.assertRaises(AssertionError):
            bench_tall.check(self.runs)

    def test_bad_measurement(self):
        for field, value in (("address", [1]), ("wall_ms", 0), ("cpu_ms", -1),
                             ("peak_kib", 0), ("load_average", "")):
            with self.subTest(field=field):
                record = copy.deepcopy(self.parallel)
                record["samples"]["first"][field] = value
                with self.assertRaises(AssertionError):
                    bench_tall.check_run(record, 0x07, "parallel", lean=False)

    def test_four_physical_cores(self):
        with patch.object(bench, "cpu_list", side_effect=[{0, 4}, {1, 5}, {2, 6}, {3, 7}]):
            bench_tall.check_cpus([0, 1, 2, 3], 4, set(range(8)))
        for group in ({0, 1}, set()):
            with patch.object(bench, "cpu_list", return_value=group), self.assertRaises(ValueError):
                bench_tall.check_cpus([0, 1, 2, 3], 4, set(range(8)))

    def test_sparse_affinity(self):
        env = self.parallel["environment"]
        env.update(cpus=4, driver_cpus="0,3,5,8", pinned_cpu=[0, 3, 5, 8])
        bench_tall.check_run(self.parallel, 0x07, "parallel", lean=False)
        env["pinned_cpu"][1] = 1
        with self.assertRaises(AssertionError):
            bench_tall.check_run(self.parallel, 0x07, "parallel", lean=False)

    def test_wrong_affinity(self):
        self.parallel["environment"]["pinned_cpu"] = [0] * 4
        with self.assertRaises(AssertionError):
            bench_tall.check(self.runs)

    def test_different_build(self):
        self.parallel["environment"]["binary_sha256"]["cylorRef"] = "0" * 64
        with self.assertRaisesRegex(AssertionError, "different tall tree builds"):
            bench_tall.check(self.runs)


class OneSet(unittest.TestCase):
    """The report refuses cases that are not one machine, one commit and one build."""

    def cases(self, **change):
        env = {"cpu": "c", "commit": "a" * 40, "binary_sha256": {"cylorRef": "1"}, "uncommitted": False}
        return {"unit": {"none": {"environment": dict(env)}}, "payload": {"ext4": {"environment": {**env, **change}}}}

    def test_one_set(self):
        bench_report.one_set(self.cases())
        for change in ({"commit": "b" * 40}, {"binary_sha256": {"cylorRef": "2"}}, {"cpu": "d"}, {"uncommitted": True}):
            with self.assertRaises(SystemExit):
                bench_report.one_set(self.cases(**change))


if __name__ == "__main__":
    unittest.main()
