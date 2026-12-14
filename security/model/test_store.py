"""Kill the native Lean test process at storage boundaries. Compare each fresh
process with the independent SQLite stores. Run with make -C security recovery.
"""
from functools import cache, partial
from hashlib import sha3_512
import multiprocessing
from pathlib import Path
import select
import signal
import sqlite3
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import cylor
from history import History, Record, index
from history_store import Publisher, Reader
import test_history
from test_crypto import SECURITY
from test_publisher import ObservedConnection
from test_verify import single_path

EXE = SECURITY / "lean/crypto/.lake/build/bin/checkStore"
APP, OTHER = b"test\0app", b"test\0app\xff"
DOC = b"\xffrecord\0"


def token(value):
    if isinstance(value, bytes):
        return value.hex() or "-"
    return str(value)


def line(*words):
    return " ".join(map(token, words))


def interrupted():
    raise InterruptedError("interrupted at SQLite boundary")


class Oracle(Publisher):
    """An exception before SQLite commit rolls the row back. For a lost
    delivery or activation acknowledgement, stop only after commit."""
    stop = None

    def _boundary(self, event):
        if event == "child_signed" and self.stop == "activated":
            self.db.activated = interrupted
        elif event == self.stop:
            interrupted()


class StoreProcess(unittest.TestCase):
    """Drive a local Lean process next to a separate SQLite store."""
    exe = EXE

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "lean"
        self.db = Path(tmp.name) / "sqlite"
        self.seed = cylor.sha512(self.id().encode())
        self.process = None

    def spawn(self, *args):
        self.process = p = subprocess.Popen(
            [self.exe, *map(token, args)],
            text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(self.cleanup, p)

    def start(self, mode, role, *args):
        self.spawn(mode, role, self.path, *args)
        if role == "publisher":
            print(self.seed.hex(), file=self.process.stdin, flush=True)
        return self.reply()

    # Tests that stay below the first stride can check every checkpoint.
    unreleased = ()

    def check_private(self, payload):
        for value in self.unreleased:
            # Never print the value, even in an assertion failure.
            if value in payload or value.hex().encode() in payload.lower():
                self.fail("unreleased checkpoint in a store image, reply or diagnostic")

    def cleanup(self, p):
        if p.poll() is None:
            p.kill()
        out, err = p.communicate(timeout=10)
        self.assertIn("Research only", err)
        self.assertIn("snapshot", err)
        self.check_private(out.encode())
        self.check_private(err.encode())

    def reply(self):
        p = self.process
        if not select.select([p.stdout], [], [], 120)[0]:
            self.fail("no reply from Lean within two minutes")
        result = p.stdout.readline()
        if not result:
            self.fail(f"Lean stopped: {p.stderr.read()}")
        self.check_private(result.encode())
        return result.rstrip("\n")

    def expect(self, expected, *words):
        print(line(*words), file=self.process.stdin, flush=True)
        self.assertEqual(self.reply(), expected)

    def kill_at(self, event, *words):
        self.expect("armed", "pause", event)
        self.expect(f"paused {event}", *words)
        self.process.kill()
        self.assertEqual(self.process.wait(timeout=10), -signal.SIGKILL)

    def close(self):
        self.process.stdin.close()
        self.process.stdin = None
        self.assertEqual(self.process.wait(timeout=10), 0)

    def reject(self, reason, mode, role, *args, seed=None, path=None):
        result = subprocess.run([EXE, mode, role, path or self.path, *map(token, args)],
                                input=token(seed or self.seed) + "\n", capture_output=True,
                                text=True, timeout=10)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(result.stdout)
        self.assertIn(reason, result.stderr)

    def publisher(self, profile, create=False):
        # Cache only deterministic XMSS trees in Python. Neither process
        # carries an allocator, certificate or row over a restart in memory.
        p = Oracle(self.db, self.seed, profile, create=create)
        self.addCleanup(p.db.close)
        self.assertEqual(self.start("create" if create else "open", "publisher",
                                    profile if create else p.pk), line("key", p.pk))
        self.check_book(p, 0)
        return p

    def check_book(self, p, calls):
        if self.unreleased:
            self.check_private((self.path / "current").read_bytes())
        active = list(p.db.execute("SELECT * FROM active ORDER BY length(prefix)"))
        certs = [cert for _, _, cert in active if cert is not None]
        address = next(("/".join(map(str, (*p._digits(prefix), used)))
                        for prefix, used, _ in reversed(active) if used < p.width), "exhausted")
        self.expect(line("state", address, calls, *certs), "state")
        for app in [APP, OTHER]:
            rows = list(p.db.execute("SELECT commitment, package, skip FROM published "
                                     "WHERE app=? ORDER BY k", (app,)))
            self.expect(line("head", len(rows), rows[-1][0] if rows else "-"), "head", app)
            for k, (_, package, skip) in enumerate(rows):
                self.expect(line("row", package, skip), "recover", app, k)
            self.expect("none", "recover", app, len(rows))

    def publish(self, p, app, k, doc):
        row = p.publish(app, k, doc)
        self.expect(line("package", row.package), "publish", app, k, doc)
        return History(p.pk, app).inspect(row).after.ordinal

    def reader(self, h, archive, create=False):
        r = Reader(self.db, h, archive=archive, create=create)
        self.addCleanup(r.db.close)
        self.assertEqual(self.start("create" if create else "open", "reader", h.pk, h.app,
                                    "archive" if archive else "compact"), "reader")
        self.check_reader(r)
        return r

    def check_reader(self, r):
        cp = r.checkpoint()
        kept = list(r.db.execute("SELECT document, package FROM accepted "
                                 "WHERE package IS NOT NULL ORDER BY k DESC"))
        gaps = ",".join(f"{a}:{b}" for a, b in cp.skipped) or "-"
        self.expect(line("state", cp.head.count, cp.head.commitment, cp.head.ordinal + 1,
                         cp.verified_prefix, int(cp.complete),
                         "-" if cp.adopted_at is None else cp.adopted_at, gaps, len(kept)), "state")
        self.expect(line("retained", *(line(*item) for item in kept)), "retained")
        tuples = []
        for a, b, bridge in r.conflicts():
            self.assertEqual(r.history.compare(a, b, bridge), "conflict")
            tuples.append(line(a.document, a.package, b.document, b.package,
                               "-" if bridge is None else bridge or "."))
        self.expect(line("evidence", *tuples), "evidence")

    def receive(self, r, row, bridge=None, flags="-", stop=None):
        args = ("receive", row.document, row.package,
                "-" if bridge is None else bridge or ".", flags)
        if stop:
            self.kill_at(stop, *args)
            # A death before rename leaves SQLite's previous image as the
            # oracle. After rename apply the same change before reopening both.
            if not stop.startswith("before-"):
                decision = r.receive(row, bridge, adopt="a" in flags, require_full="f" in flags)
                self.assertIn(decision, ["linked", "adopted", "bridged"]
                              if stop == "checkpoint" else ["conflict"])
            r.db.close()
            return self.reader(r.history, r.archive)
        decision = r.receive(row, bridge, adopt="a" in flags, require_full="f" in flags)
        self.expect(decision, *args)
        self.check_reader(r)
        return decision


class StoreTest(StoreProcess):
    def test_publisher(self):
        with patch.object(cylor, "Xmss", cache(cylor.Xmss)), \
             patch.object(sqlite3, "connect", partial(sqlite3.connect, factory=ObservedConnection)):
            p = self.publisher(0x10, create=True)
            self.unreleased = p._signer.slot(()).z[32::32]
            self.reject("lock", "open", "publisher", p.pk)
            with self.assertRaises(sqlite3.OperationalError):
                Publisher(self.db, self.seed, 0x10)
            # The first parent signs, but its installation is uncommitted.
            # Child 0 is lost. Child 1 survives the second crash, exact cert and all.
            for event, stop, address in [
                ("before-activated", "child_signed", "1"),
                ("activated", "activated", "1/0"),
                ("reserved", "reserved", "1/1"),
                ("before-published", "before_commit", "1/2"),
                ("published", "committed", "1/3"),
            ]:
                with self.subTest(event=event):
                    p.stop = stop
                    with self.assertRaises(InterruptedError):
                        p.publish(APP, 0, DOC)
                    p.db.close()
                    self.kill_at(event, "publish", APP, 0, DOC)
                    p = self.publisher(0x10)
                    certs = list(p._signer.certs.values())
                    self.expect(line("state", address, 0, *certs), "state")
                    self.assertEqual(p.recover(APP, 0) is not None, event == "published")

            self.assertEqual(self.publish(p, APP, 0, DOC), 514)
            self.expect("conflict", "publish", APP, 0, b"other")
            self.expect("refused", "publish", APP, 2, DOC)
            self.check_book(p, 0)
            self.assertEqual(self.publish(p, OTHER, 0, DOC), 515)
            self.expect(line("signature", p.plain(b"ctx", b"")), "plain", b"ctx", b"")
            self.assertEqual(self.publish(p, APP, 1, b"next"), 517)
            # This image holds the parent certificate and signed child rows.
            self.unreleased += p._signer.slot((1,)).z[32::32]
            self.assertEqual(len(self.unreleased), 32)
            self.check_book(p, 3)
            self.close()
            p.db.close()

            self.reject("create", "create", "publisher", 16)
            self.reject("wrong store", "open", "publisher", p.pk[:-1] + bytes([p.pk[-1] ^ 1]))
            self.reject("seed", "open", "publisher", p.pk, seed=bytes(64))
            self.reject("wrong store", "open", "reader", p.pk, APP, "compact")
            p = self.publisher(0x10)
            self.assertEqual(self.publish(p, APP, 0, DOC), 514)
            self.check_book(p, 0)
            self.close()

    def test_exhaustion(self):
        with patch.object(cylor, "Xmss", cache(cylor.Xmss)):
            p = self.publisher(0, create=True)
            for i in range(511):
                doc = i.to_bytes(2, "big")
                self.expect(line("signature", p.plain(b"ctx", doc)), "plain", b"ctx", doc)
            self.assertEqual(self.publish(p, APP, 0, DOC), 511)
            self.check_book(p, 512)
            p.db.close()
            self.close()
            p = self.publisher(0)
            with self.assertRaisesRegex(RuntimeError, "exhausted"):
                p.publish(APP, 1, DOC)
            self.expect("exhausted", "publish", APP, 1, DOC)
            self.expect("exhausted", "plain", b"ctx", b"")
            self.assertEqual(self.publish(p, APP, 0, DOC), 511)
            self.expect("conflict", "publish", APP, 0, b"different")
            self.check_book(p, 0)
            self.close()

    def test_readers(self):
        t = test_history.HistoryTest
        t.setUpClass()
        rows, skips = t.rows, t.skips
        for archive in [False, True]:
            with self.subTest(archive=archive):
                self.path = self.path.with_name(f"reader-{archive}")
                self.db = self.db.with_name(f"sqlite-{archive}")
                r = self.reader(t.h, archive, create=True)
                if archive:
                    r = self.receive(r, rows[1], flags="a", stop="checkpoint")
                else:
                    self.assertEqual(self.receive(r, rows[0], flags="f"), "linked")
                proof = b"".join(skips[r.head.count:3])
                r = self.receive(r, rows[3], proof, stop="before-checkpoint")
                r = self.receive(r, rows[3], proof, stop="checkpoint")
                self.assertEqual(self.receive(r, rows[4], flags="f"), "incomplete")
                r = self.receive(r, t.other3, stop="before-evidence")
                r = self.receive(r, t.other3, stop="evidence")
                self.assertEqual(self.receive(r, rows[5], skips[4]), "bridged")
                r = self.receive(r, rows[6], stop="checkpoint")
                self.assertEqual(self.receive(r, rows[3]), "stale" if archive else "old")
                # A contradiction that requires the entire bridge, alongside
                # the existing same-index evidence which has no bridge.
                proof = t.h.inspect(t.lower).skip
                self.assertEqual(self.receive(r, t.next8), "gap")
                r = self.receive(r, t.next8, proof, stop="evidence")
                self.assertEqual(len(list(r.conflicts())), 2)
                self.assertEqual(r.head, t.heads[7])
                self.assertEqual(r.checkpoint().skipped, ((2 if archive else 1, 3), (4, 5)))
                self.close()
                r.db.close()

    def test_scope(self):
        # One actual signature path with synthetic siblings. No trees to build.
        key, *_ = single_path(0, (7,))
        h = History(key, APP)
        c = h.genesis.commitment
        *_, sig = single_path(0, (7,), h.context(0, c), DOC)
        first = Record(DOC, index(0) + c + sig)
        self.reject("existing", "open", "publisher", key)
        self.reject("existing", "open", "reader", key, APP, "compact")
        self.assertFalse(self.path.exists())
        r = self.reader(h, False, create=True)
        current = self.path / "current"
        genesis = current.read_bytes()
        self.reject("lock", "open", "reader", key, APP, "compact")
        # A second directory must not borrow the live store's image
        # while holding a lock on a different inode.
        for link in ["symlink", "hardlink"]:
            alias = self.path.with_name(link)
            alias.mkdir()
            if link == "symlink":
                (alias / "current").symlink_to(self.path / "current")
            else:
                (alias / "current").hardlink_to(self.path / "current")
            self.reject("current", "open", "reader", key, APP, "compact", path=alias)
            (alias / "current").unlink()
        with self.assertRaises(sqlite3.OperationalError):
            Reader(self.db, h)
        # A failed write must not release an acceptance or advance the head.
        self.close()
        r.db.close()
        pending = self.path / "pending"
        pending.mkdir()
        failed = subprocess.run([EXE, "open", "reader", self.path, token(key), token(APP), "compact"],
                                input=line("receive", DOC, first.package, "-", "f") + "\n",
                                text=True, capture_output=True, timeout=10)
        self.assertNotEqual(failed.returncode, 0)
        self.assertEqual(failed.stdout, "reader\n")
        self.assertIn("pending", failed.stderr)
        pending.rmdir()
        r = self.reader(h, False)
        r = self.receive(r, first, flags="f", stop="checkpoint")
        self.close()
        r.db.close()

        self.reject("create", "create", "reader", key, APP, "compact")
        self.reject("wrong store", "open", "publisher", key)
        self.reject("wrong store", "open", "reader", key, APP, "archive")
        self.reject("wrong store", "open", "reader", key, OTHER, "compact")
        self.reject("wrong store", "open", "reader", key[:-1] + bytes([key[-1] ^ 1]), APP, "compact")
        saved = current.read_bytes()
        # Negative control for this research store only. Unlike a process
        # kill, restoring a complete old snapshot silently loses coverage.
        self.assertNotEqual(saved, genesis)
        current.write_bytes(genesis)
        self.assertEqual(self.start("open", "reader", key, APP, "compact"), "reader")
        self.expect(line("state", 0, c, 0, 0, 1, "-", "-", 0), "state")
        self.close()

        # Test revision and record verification independently of the checksum.
        body = saved[64:]
        for before, after, error in [(b"local-reader-v2", b"local-reader-v1", "wrong store"),
                                     (DOC, b"X" * len(DOC), "reader open failed")]:
            changed = body.replace(before, after, 1)
            self.assertNotEqual(changed, body)
            current.write_bytes(sha3_512(changed).digest() + changed)
            self.reject(error, "open", "reader", key, APP, "compact")
        current.write_bytes(saved[:-1])
        self.reject("damaged", "open", "reader", key, APP, "compact")
        current.write_bytes(saved)
        current.rename(pending)
        self.reject("current", "open", "reader", key, APP, "compact")
        self.reject("create", "create", "reader", key, APP, "compact")


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    unittest.main(verbosity=2)
