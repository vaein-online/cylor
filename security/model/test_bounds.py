"""Regression checks for the calculations published in BOUNDS.md."""

import unittest
from fractions import Fraction
from unittest.mock import patch

import bounds
from bench_tables import SECURITY
from exposure import count, examples
from profile_defaults import required_positions


class Workload(unittest.TestCase):
    def test_two_documents(self):
        # Lose child 0. In child 1 sign, interrupt, sign again. Retransmit twice.
        x = count(0x11, 2, burns=1, lost_children=1, retries=2)
        self.assertEqual((x.positions, x.slots, x.keys, x.used_keys), (1027, (1, 2), 3, 2))
        self.assertEqual((x.certificates, x.calls, x.expansions), (2, 5, 13))
        self.assertEqual(x.retries, 2)
        self.assertEqual(count(0x11, 2, burns=1, lost_children=1).calls, x.calls)

    def test_block_and_slot(self):
        self.assertEqual(count(0x22, 0).keys, 2)
        for n, slots, keys, used in [(1024, (1, 1, 1), 6, 3),
                                     (1025, (1, 1, 1), 6, 4),
                                     (2048, (1, 1, 1), 6, 4),
                                     (2049, (1, 1, 2), 8, 5),
                                     (2048**2 + 1, (1, 2, 2049), 4104, 4101)]:
            x = count(0x22, n)
            self.assertEqual((x.slots, x.keys, x.used_keys), (slots, keys, used))

    def test_roots_and_capacity(self):
        x = count(0x11, 1024, roots=2)
        self.assertEqual((x.slots, x.calls, x.keys, x.expansions), ((2, 2), 2050, 4, 18))
        self.assertEqual(count(0x11, 1024**2 - 1024, lost_children=1).positions, 1024**2)
        with self.assertRaises(ValueError):
            count(0x11, 1024**2 - 1024, lost_children=1, burns=1)
        with self.assertRaises(ValueError):
            count(0x01, 1, lost_children=1)
        with self.assertRaises(ValueError):
            count(0x22, 1, roots=0)

    def test_planning_examples(self):
        cases = dict(examples())
        self.assertEqual(set(cases), {0x11, 0x22})
        for p, x in cases.items():
            self.assertEqual(x.positions, required_positions(p, x.completed))
            self.assertEqual(x.retries, x.completed)
            self.assertEqual(x.roots, 1)


class Binding(unittest.TestCase):
    def test_chosen_and_fixed(self):
        n = 1 << 512
        self.assertEqual(bounds.chosen_openings(3), (Fraction(3, n), Fraction(400 * 64, n)))
        # Three honest frames have three pairs. Two further queries, plus a guess.
        self.assertEqual(bounds.fixed_opening(2, 3),
                         (Fraction(3 + 3 * 3, n), Fraction(3 + 8 * 3 * 25, n)))
        self.assertEqual(bounds.chosen_openings(n), (1, 1))
        self.assertEqual(bounds.fixed_opening(n, 1), (1, 1))

    def test_no_missing_targets_or_budget(self):
        for q, frames in [(2, None), (2, 0), (None, 1), (-1, 1)]:
            with self.assertRaises(ValueError):
                bounds.fixed_opening(q, frames)

    def test_round_up(self):
        self.assertEqual(bounds.power_ceiling(Fraction(1, 8)), "2^-3")
        self.assertEqual(bounds.power_ceiling(Fraction(1, 8) + Fraction(1, 1 << 512)), "2^-2")


class Estimates(unittest.TestCase):
    def test_indexed_hashing(self):
        q = 1 << 250
        old = bounds.message_estimate(q, 1024, indexed=False)
        indexed = bounds.message_estimate(q, 1024, indexed=True)
        self.assertAlmostEqual(old - indexed, 8 * 1023 * (q + 1024)**2 / (1 << 512))
        self.assertAlmostEqual(bounds.crossing(1, 1024), 248.23, places=2)
        self.assertAlmostEqual(bounds.crossing(1, 1024, indexed=True), 248.50, places=2)

    def test_published_tables(self):
        guide = (SECURITY / "BOUNDS.md").read_text()
        tables = [part for part in bounds.assessment().split("\n\n") if part.startswith("|")]
        self.assertEqual(len(tables), 4)
        for table in tables:
            self.assertIn("\n\n" + table + "\n\n", guide)

    def test_unsupported_probabilities_stay_unknown(self):
        # There is no concrete numeric path. Even a zero heuristic cannot
        # discharge a missing KDF, XMSS or SHA3 hypothesis.
        with patch.object(bounds, "crossing", return_value=0):
            claims, rest = bounds.assessment().split("Workload assumptions")
        self.assertEqual(claims.count("Concrete probability unknown."), 3)
        self.assertIn("Pr[violation] + Pr[located forgery] + Pr[step collision]", claims)
        self.assertIn("Random function only", rest)
        self.assertIn("XMSS heuristic only", rest)


if __name__ == "__main__":
    unittest.main()
