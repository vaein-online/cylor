"""Executable examples for cylor-xmss-history.md. Run with make history."""
import multiprocessing
import sqlite3
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from cylor import F, U32, Signer, link_fn, path, sha512, sizes, verify
from history import HEADER, Head, History, Record, index, randomized_document
from history_store import Publisher, Reader


APP = b"history demonstration"
ADDRESSES = [(0, 0, 0), (0, 0, 1), (0, 0, 1023), (0, 0, 1024),
             (0, 0, 2047), (0, 1, 0), (0, 1, 2)]


class HistoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        s = cls.signer = Signer(sha512(b"Cylor history revision 2 public example"), 0x22)
        h = cls.h = History(s.PK, APP)

        def make(k, c, a, m, x=None):
            sig = s.sign_at(a, x or h.context(k, c), m)
            return Record(m, index(k) + c + sig)

        cls.rows, cls.heads, cls.skips = [], [h.genesis], []
        for k, a in enumerate(ADDRESSES):
            row = make(k, cls.heads[-1].commitment, a, f"record {k}".encode())
            entry = h.inspect(row)
            cls.rows.append(row)
            cls.heads.append(entry.after)
            cls.skips.append(entry.skip)

        # Distinct physical positions, including the alternative logical history.
        cls.other3 = make(3, cls.heads[3].commitment, (0, 0, 1025), b"alternate 3")
        cls.other4 = make(4, h.inspect(cls.other3).after.commitment, (0, 0, 1026), b"alternate 4")
        cls.lower = make(7, cls.heads[7].commitment, (0, 0, 1000), b"out of order")
        cls.next8 = make(8, h.inspect(cls.lower).after.commitment, (0, 1, 6), b"after lower")
        cls.too_close = make(8, cls.heads[7].commitment, (0, 1, 3), b"no space")
        cls.impossible = make(3, cls.heads[3].commitment, (0, 0, 2), b"impossible")
        cls.wrong_init = make(0, bytes(64), (0, 0, 3), b"wrong genesis")
        c = cls.heads[1].commitment
        cls.legacy = make(1, c, (0, 0, 4), b"old", F(b"history-message-v1", APP, index(1), c))

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / "reader"

    def test_vector_and_reverse_links(self):
        self.assertEqual(self.h.genesis.commitment.hex(),
            "876ba641f84c5c83413bd0f431df6d2786ce68861e22b94ef1bcdf54d057a784"
            "c24fd4f9685254bdf1b5b0a638bd48b0f342809293b1d146b0c59585b2e40a90")
        self.assertEqual(sha512(self.rows[0].package).hex(),
            "24e2b0fcc1625591ee84908a425fbc42c69ecbdaca12b66f6a7846644be157e5"
            "74e8b9e148169c8852f2f1f3075335fe25b4ec8a4f3e88facf1e0382b49d3c51")
        self.assertEqual(self.heads[-1].commitment.hex(),
            "b1228b21fcb7a7b8335b7017d46f991298dd425349ebcf02ca7f7f26a14e2480"
            "6844a63ff3116e7b0c9ab238951e02868a4b91875ff157250fcdc80212410317")
        self.assertEqual((len(self.h.pk), self.h.package_size, self.h.skip_size), (397, 28249, 76))
        _, _, desc, sig = sizes(0x22)
        for k, prefix in [(3, (0, 0)), (5, (0,))]:
            pos = HEADER + 1 + (68 + desc + sig) * len(prefix) + 4
            link = link_fn(self.signer.cfg, self.signer.N, prefix)
            self.assertEqual(link(self.rows[k].package[pos:pos + 64]),
                             self.rows[k-1].package[pos:pos + 64])

    def test_all_intervals(self):
        for k, row in enumerate(self.rows):
            for n in range(k + 1):
                data = b"".join(self.skips[n:k])
                with self.subTest(k=k, n=n), Reader(f"{self.db}-{n}-{k}", self.h,
                                                    create=True) as r:
                    for prior in self.rows[:n]:
                        self.assertEqual(r.receive(prior), "linked")
                    if k > n:
                        self.assertEqual(r.receive(row), "gap" if n else "authentic")
                        self.assertEqual(r.receive(row, data, require_full=True), "incomplete")
                        self.assertEqual(r.head, self.heads[n])
                    self.assertEqual(r.receive(row, data), "bridged" if k > n else "linked")
                    cp = r.checkpoint()
                    self.assertEqual(cp.head, self.heads[k+1])
                    self.assertEqual(cp.complete, k == n)
                    self.assertEqual(cp.verified_prefix, n if n < k else k+1)
                    self.assertEqual(cp.skipped, ((n, k),) if k > n else ())

    def test_adoption_coverage_and_restart(self):
        with Reader(self.db, self.h, create=True) as r:
            self.assertEqual(r.receive(self.rows[1]), "authentic")
            self.assertEqual(r.receive(self.rows[1], adopt=True, require_full=True), "incomplete")
            self.assertEqual(r.head, self.h.genesis)
            self.assertEqual(r.receive(self.rows[1], adopt=True), "adopted")
            with self.assertRaises(ValueError):
                r.receive(self.rows[3], adopt=True)
            self.assertEqual(r.receive(self.rows[3], self.skips[2]), "bridged")
            self.assertEqual(r.receive(self.rows[5], self.skips[4]), "bridged")
        with Reader(self.db, self.h) as r:
            self.assertEqual(r.receive(self.rows[6], require_full=True), "incomplete")
            self.assertEqual(r.receive(self.rows[6]), "linked")
            cp = r.checkpoint()
            self.assertEqual(cp.head, self.heads[-1])
            self.assertEqual(cp.adopted_at, 1)
            self.assertEqual(cp.skipped, ((2, 3), (4, 5)))
            self.assertFalse(cp.complete)
            self.assertEqual(cp.verified_prefix, 0)
            self.assertEqual(r.receive(self.rows[4]), "old")
        with self.assertRaises(ValueError):
            Reader(self.db, History(self.h.pk, b"unrelated"))

    def test_same_index_and_archived_evidence(self):
        with Reader(self.db, self.h, create=True, archive=True) as r:
            for row in self.rows[:4]:
                self.assertEqual(r.receive(row, require_full=True), "linked")
            self.assertEqual(r.receive(self.rows[3]), "stale")
            self.assertEqual(r.receive(self.other3), "conflict")
            self.assertEqual(r.receive(self.other4), "conflict")
            self.assertEqual(r.head, self.heads[4])
            self.assertEqual(r.receive(self.rows[4]), "linked")
            self.assertEqual(r.receive(self.other3), "conflict")
            self.assertEqual(r.receive(self.rows[3]), "stale")
        with Reader(self.db, self.h, archive=True) as r:
            self.assertEqual(r.head, self.heads[5])
            self.assertEqual([self.h.compare(*args) for args in r.conflicts()], ["conflict"]*3)
        with self.assertRaises(ValueError):
            Reader(self.db, self.h)  # Never silently downgrade archive retention.

    def test_compare(self):
        compare = self.h.compare
        a, b, c = self.rows[3], self.rows[4], self.rows[6]
        bridge = self.skips[4] + self.skips[5]
        self.assertEqual(compare(a, a), "agree")
        self.assertEqual(compare(a, b), "agree")
        self.assertEqual(compare(a, self.other3), "conflict")
        self.assertEqual(compare(a, self.other4), "conflict")
        self.assertEqual(compare(a, self.other4, bridge), "conflict")
        self.assertEqual(compare(a, c), "inconclusive")
        self.assertEqual(compare(c, a, bridge), "agree")
        self.assertEqual(compare(a, c, bridge[1:]), "inconclusive")
        self.assertEqual(compare(self.other3, c, bridge), "inconclusive")
        self.assertEqual(compare(a, self.legacy), "inconclusive")

    def test_bridge_bytes_and_order_evidence(self):
        with Reader(self.db, self.h, create=True) as r:
            for row in self.rows[:4]:
                r.receive(row)
            good = self.skips[4] + self.skips[5]
            for malformed in (b"", good[:-1], good+b"!", U32(self.h.width)+good[4:]):
                self.assertEqual(r.receive(self.rows[6], malformed), "bad_bridge")
            # The order of unconfirmed bytes cannot establish a conflict.
            self.assertEqual(r.receive(self.rows[6], self.skips[5]+self.skips[4]), "gap")
            self.assertEqual(r.head, self.heads[4])
            self.assertEqual(r.receive(self.rows[6], good), "bridged")
            self.assertEqual(r.receive(self.next8), "gap")
            self.assertEqual(r.receive(self.next8, self.h.inspect(self.lower).skip), "conflict")
            self.assertEqual(r.receive(self.too_close), "conflict")
            self.assertEqual(r.receive(self.lower), "conflict")
            self.assertEqual(r.head, self.heads[-1])
        with Reader(self.db, self.h) as r:
            proofs = list(r.conflicts())
            self.assertEqual(len(proofs), 3)
            self.assertEqual(proofs[0][2], self.h.inspect(self.lower).skip)
            self.assertTrue(all(self.h.compare(*item) == "conflict" for item in proofs))
            self.assertEqual(r.checkpoint().verified_prefix, 4)

    def test_package_checks(self):
        with Reader(self.db, self.h, create=True) as r:
            m, p = self.rows[6].document, self.rows[6].package
            for row in (self.legacy, self.wrong_init, Record(m, p+b"!"), Record(m, p[:-1]),
                        Record(m+b"!", p), Record(m, index(5)+p[48:]),
                        Record(m, p[:48]+bytes(64)+p[HEADER:])):
                self.assertEqual(r.receive(row), "invalid")
            self.assertEqual(r.receive(self.impossible), "impossible")
            self.assertEqual(r.head, self.h.genesis)

    def test_profiles_and_privacy(self):
        for profile in range(256):
            key_len, sig_len, _, _ = sizes(profile)
            h = History(U32(3)+bytes([profile])+bytes(key_len-5), APP)
            self.assertEqual(h.skip_size, 4*h.depth+64)
            self.assertEqual(h.package_size, sig_len+112)
            self.assertEqual(h.ordinal([h.width-1]*h.depth), h.capacity-1)
            self.assertEqual(len(index(h.capacity-1)), 48)
            self.assertTrue(h.exhausted(Head(h.capacity, bytes(64), h.capacity-1)))
        with self.assertRaises(OverflowError):
            index(2**384)
        x = self.h.context(0, self.h.genesis.commitment)
        other = History(self.h.pk, b"other")
        d = self.h.digest(x, b"same")
        self.assertNotEqual(d, other.digest(other.context(0, other.genesis.commitment), b"same"))
        self.assertNotEqual(d, self.h.digest(self.h.context(1, self.heads[1].commitment), b"same"))
        self.assertNotEqual(randomized_document(b"same"), randomized_document(b"same"))


class Interrupted(Exception):
    pass


class InterruptedPublisher(Publisher):
    stop = None

    def _boundary(self, event):
        if event == self.stop:
            raise Interrupted()


class PublicationTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / "publisher"
        self.seed = sha512(self.id().encode())

    def test_exclusive_owner(self):
        with Publisher(self.db, self.seed, 0, create=True) as p:
            first = p.publish(APP, 0, b"once")
            with self.assertRaises(sqlite3.OperationalError):
                Publisher(self.db, self.seed, 0)
        with self.assertRaises(FileExistsError):
            Publisher(self.db, self.seed, 0, create=True)
        with self.assertRaises(ValueError):
            Publisher(self.db, sha512(b"another test seed"), 0)
        with Publisher(self.db, self.seed, 0) as p:
            self.assertEqual(p.publish(APP, 0, b"once"), first)

    def test_recovery_and_idempotence(self):
        with self.assertRaises(sqlite3.OperationalError):
            Publisher(self.db, self.seed, 0)
        for i, event in enumerate(("reserved", "signed", "before_commit", "committed")):
            with self.assertRaises(Interrupted), InterruptedPublisher(
                    self.db, self.seed, 0, create=i == 0) as p:
                self.assertIsNone(p.recover(APP, 0))
                p.stop = event
                p.publish(APP, 0, b"first")
        with Publisher(self.db, self.seed, 0) as p:
            h = History(p.pk, APP)
            saved = p.recover(APP, 0)
            row = p.publish(APP, 0, b"first")
            self.assertEqual(saved, (row.package, h.inspect(row).skip))
            self.assertEqual(h.inspect(row).after.ordinal, 3)
            with self.assertRaises(ValueError):
                p.publish(APP, 0, b"different")
            with self.assertRaises(ValueError):
                p.publish(APP, 2, b"gap")
            self.assertEqual(h.inspect(p.publish(APP, 1, b"second")).after.ordinal, 4)

    def test_child_restart_and_two_applications(self):
        with self.assertRaises(Interrupted), InterruptedPublisher(
                self.db, self.seed, 0x10, create=True) as p:
            p.stop = "child_signed"
            p.publish(APP, 0, b"unpublished")
        other = b"invoices"
        with Publisher(self.db, self.seed, 0x10) as p:
            h, g = History(p.pk, APP), History(p.pk, other)
            a, b = p.publish(APP, 0, b"same"), p.publish(other, 0, b"same")
            self.assertEqual(h.inspect(a).after.ordinal, 512)
            self.assertEqual(g.inspect(b).after.ordinal, 513)
            for ctx in (h.context(1, h.inspect(a).after.commitment),
                        F(b"history-message-v1", APP, index(0), bytes(64))):
                with self.assertRaises(ValueError):
                    p.plain(ctx, b"reserved")
            plain = p.plain(b"other", b"standalone")
            self.assertEqual(verify(p.pk, b"other", b"standalone", plain), (1, 2))
        with Publisher(self.db, self.seed, 0x10) as p:
            certificate = p._signer.certs[(), 1]
            self.assertTrue(a.package[HEADER+1:].startswith(certificate))
            a1, b1 = p.publish(APP, 1, b"second"), p.publish(other, 1, b"second")
            self.assertEqual(h.inspect(a1).after.ordinal, 515)
            self.assertTrue(a1.package[HEADER+1:].startswith(certificate))
            self.assertEqual(h.compare(a, a1), "agree")
            self.assertEqual(g.compare(b, b1), "agree")
            self.assertEqual(h.compare(a, b), "inconclusive")

    def test_terminal_physical_position(self):
        with Publisher(self.db, self.seed, 0, create=True) as p:
            for _ in range(511):
                p._reserve()
            last = p.publish(APP, 0, b"last")
        with Publisher(self.db, self.seed, 0) as p:
            h = History(p.pk, APP)
            self.assertTrue(h.exhausted(h.inspect(last).after))
            with self.assertRaisesRegex(RuntimeError, "exhausted"):
                p.publish(APP, 1, b"later")
            self.assertEqual(p.publish(APP, 0, b"last"), last)


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    unittest.main(verbosity=2)
