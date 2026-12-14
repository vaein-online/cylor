"""Checks for the conditional reduction and the shared random-function proof."""

import unittest
from collections import Counter
from fractions import Fraction
from itertools import product

from bench_tables import SECURITY
from bounds import power_ceiling, reduction_tables
from exposure import count, examples
from reduction import (combine, combine_joint, ideal_kdf, ideal_xmss, overhead,
                       xmss_costs, xmss_queries)


class Reduction(unittest.TestCase):
    def test_resources(self):
        self.assertEqual(xmss_costs(10), (6707196, 6028, 6456))
        # Lose one child after invocation, interrupt once in the next,
        # commit twice and retry both. Two parent and three bottom calls.
        x = count(0x11, 2, burns=1, lost_children=1, retries=2)
        self.assertEqual(overhead(x, verifications=8, records=5, history=44),
                         (26498740, 19509))
        # Half-used height-10 tree. Allow only 512 sequential queries.
        half = count(0x00, 0)
        self.assertEqual(overhead(half, verifications=0, records=0, history=0),
                         (2 * (1 + 5) + 6707196 + 512 * 6028 + 6456, 513))
        with self.assertRaises(ValueError):
            overhead(half, verifications=0, records=-1, history=0)

    def test_multiple_roots(self):
        # Even the unused second block of each root can be a target.
        x = count(0x22, 0, roots=3)
        p = Fraction(1, 100)
        self.assertEqual(combine(x, extract=p, expand=2*p, xmss=3*p), 27*p)
        self.assertEqual(combine(x, extract=0, expand=0, xmss=1), 1)
        # A single reduction pads only its target, and checks one output.
        self.assertEqual(overhead(x, verifications=0, records=0, history=0),
                         (2 * (3 + 24) + 6 * 6707196 + 1024 * 6028 + 6456, 3 * 2049))

    def test_ideal_hmac(self):
        n = 1 << 512
        self.assertEqual(ideal_kdf(2, 3), (Fraction(7, n), Fraction(16, 1 << 256) + Fraction(3, n)))
        self.assertEqual(ideal_kdf(n, 1), (1, 1))
        for q, e in [(0, -1), (None, 2), (-1, 1)]:
            with self.assertRaises(ValueError):
                ideal_kdf(q, e)

    def test_missing_hypotheses(self):
        x = count(0x11, 2)
        for term in ('extract', 'expand', 'xmss'):
            values = dict(extract=0, expand=0, xmss=0)
            del values[term]
            self.assertIsNone(combine(x, **values))
        for kdf in ideal_kdf(1 << 128, x.expansions):
            self.assertIsNone(combine(x, extract=0, expand=kdf))
        with self.assertRaises(ValueError):
            combine(x, extract=0, expand=0, xmss=2)

    def test_tables(self):
        guide = (SECURITY / "REDUCTION.md").read_text()
        tables = [part for part in reduction_tables().split("\n\n") if part.startswith("|")]
        self.assertEqual(len(tables), 3)
        for table in tables[:2]:
            self.assertIn("\n\n" + table + "\n\n", guide)
        self.assertIn("\n\n" + tables[2] + "\n\n", (SECURITY / "XMSS-BOUND.md").read_text())


class SharedFunction(unittest.TestCase):
    def test_coupled_tables(self):
        # One-bit example in XMSS-BOUND.md. Slots 0..3 encode (seed, chain).
        # Slots 4..5 and 6..7 are the two step keys, indexed by masked input.
        bits = range(2)
        for m0, m1 in product(bits, repeat=2):
            real, changed = Counter(), Counter()
            base, hits = Counter(), Counter()
            for seed, table in product(bits, product(bits, repeat=8)):
                i = 2 * seed
                x0, other = table[i:i+2]
                x1 = table[4 + (x0 ^ m0)]
                x2 = table[6 + (x1 ^ m1)]
                # Scale by the 16 choices of programmed answers below.
                real[seed, table, other, x2, x1] += 16
                for a, b, c, d in product(bits, repeat=4):
                    locations = (i, i+1, 4 + (a ^ m0), 6 + (c ^ m1))
                    new = list(table)
                    for address, value in zip(locations, (a, b, c, d)):
                        new[address] = value
                    changed[seed, tuple(new), b, d, c] += 1
                    # Given the base table and visible b, d, each hidden
                    # triple (seed, a, c) occurs once. Each address hits
                    # on exactly four of those eight triples.
                    base[table, b, d, seed, a, c] += 1
                    hits.update((table, b, d, address) for address in locations)
            self.assertEqual(real, changed)
            self.assertEqual(len(base), 256 * 4 * 8)
            self.assertEqual(set(base.values()), {1})
            self.assertEqual(len(hits), 256 * 4 * 8)
            self.assertEqual(set(hits.values()), {4})

    def test_queries_and_capacity(self):
        # Even with no signing or public queries the challenger builds and verifies.
        self.assertEqual(xmss_queries(0, 10, 0), 6707196 + 6456)
        self.assertEqual(xmss_queries(3, 10, 1024), 3 + 12886324)
        for h in (10, 16, 20):
            self.assertEqual(xmss_queries(0, h, 1 << h) - xmss_queries(0, h, 0), 6028 << h)
            with self.assertRaises(ValueError):
                ideal_xmss(0, h, (1 << h) + 1)
        for inputs in ((-1, 10, 0), (None, 10, 1), (0, 11, 0), (1, 10, -1), (0, 10, None)):
            with self.assertRaises(ValueError):
                ideal_xmss(*inputs)

    def test_one_key(self):
        n = 1 << 512
        q = 6713652 + 6028 + 7
        # 1024 leaves, including 1023 without signatures. Only the hidden
        # value term pays for a choice of leaf, chain and earlier position.
        classical = q * (q - 1) // 2 + 2012160 * (q + 1)
        quantum = 400 * (q + 1)**3 + 2012160 * (2 * q + 1)**2
        self.assertEqual(ideal_xmss(7, 10, 1), (Fraction(classical, n), Fraction(quantum, n)))
        self.assertEqual(ideal_xmss(n, 10, 0), (1, 1))

    def test_all_blocks_and_roots(self):
        x = count(0x22, 0, roots=3)
        p = Fraction(1, 100)
        self.assertEqual(combine_joint(x, kdf=p, xmss=2*p), 3*p + 6*2*p)
        self.assertEqual(combine_joint(x, kdf=0, xmss=Fraction(1, 5)), 1)
        self.assertIsNone(combine_joint(x, kdf=0))
        self.assertIsNone(combine_joint(x, xmss=0))
        with self.assertRaises(ValueError):
            combine_joint(x, kdf=0, xmss=False)

    def test_round_after_composition(self):
        x = count(0x11, 365000, burns=91250, lost_children=1, retries=365000)
        q2 = (1 << 128) + 30506621864
        kdf = ideal_kdf(q2, 1793)[0]
        key = ideal_xmss(q2, 10, 1024)[0]
        self.assertEqual(power_ceiling(key), "2^-256")
        total = combine_joint(x, kdf=kdf, xmss=key)
        self.assertEqual(total, kdf + 448 * key)
        self.assertLess(Fraction(1, 1 << 249), total)
        self.assertLessEqual(total, Fraction(1, 1 << 248))
        self.assertEqual(power_ceiling(total), "2^-248")

        # The high-volume quantum sum is close to the next power of two.
        x = dict(examples())[0x22]
        q2 = (1 << 128) + 128566382292016
        total = combine_joint(x, kdf=ideal_kdf(q2, x.expansions)[1],
                              xmss=ideal_xmss(q2, 10, 1024)[1])
        self.assertLess(Fraction(996, 1000), total * (1 << 99))
        self.assertLess(total * (1 << 99), Fraction(997, 1000))
        self.assertEqual(power_ceiling(total), "2^-99")


if __name__ == "__main__":
    unittest.main()
