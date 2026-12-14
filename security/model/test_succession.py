"""Trustee and offline archive fixtures for SUCCESSION.md."""
from dataclasses import replace
import multiprocessing
import os
from pathlib import Path
from secrets import token_bytes
from tempfile import TemporaryDirectory
import unittest

from cylor import U32, verify
from history import History
from history_store import Publisher, Reader
from profile_defaults import required_positions
from succession import APP, CONTEXT, PROFILE, Entry, PinBook, Register, schedule


# Structurally valid stand-ins for the decision table. The archive test below
# uses two independently generated disposable keys and real signatures.
A = U32(3) + bytes([PROFILE]) + bytes(128) + U32(4) + bytes(128)
B, C = A[:-1] + b"b", A[:-1] + b"c"
START = Register(A)
VETO = Entry(1, A, None, "scheduled")
CUT = replace(VETO, new=B)
FIRST = Register(A, (VETO, CUT))
NEXT = Entry(2, B, None, "retired")
SECOND = Register(A, FIRST.entries + (NEXT, replace(NEXT, new=C)))


def interrupt(path, before):
    with PinBook(path, A, 1) as pins:
        def trace(sql):
            if before and sql == "COMMIT":
                os._exit(41)  # both inserts executed, neither committed

        pins.db.set_trace_callback(trace)
        pins.confirm(CUT, FIRST)
        os._exit(42)  # committed, acknowledgement lost


class Decisions(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "reader"
        with PinBook(self.path, A, 1, create=True) as pins:
            self.assertEqual(pins.current(START), A)

    def refuse(self, pins, offer, trustee):
        before = pins.saved()
        self.assertEqual(pins.confirm(offer, trustee), "refused")
        self.assertEqual(pins.saved(), before)

    def test_trigger(self):
        self.assertEqual(required_positions(PROFILE, 30 * (60 + 40)), 4774)
        self.assertEqual(required_positions(PROFILE, 3 * (10 + 30)), 1174)
        self.assertEqual(schedule(1175, 4), "continue")
        self.assertEqual(schedule(1174, 4), "prepare")
        # Two entire children remain. The next parent reservation burns
        # before activation, leaving only the final child available.
        self.assertEqual(schedule(2 * 1024, 4), "continue")
        self.assertEqual(schedule(1024, 4), "prepare")
        self.assertEqual(schedule(1024**2, 3), "prepare")
        self.assertEqual(schedule(1, 1), "prepare")
        self.assertEqual(schedule(0, 1), "stop")
        self.assertEqual(schedule(1175, 0), "stop")
        self.assertEqual(schedule(1024**2 + 1, 4), "stop")
        for missing in (None, float("nan"), -1):
            self.assertEqual(schedule(missing, 4), "stop")
            self.assertEqual(schedule(1175, missing), "stop")

    def test_scheduled(self):
        with PinBook(self.path, A, 1) as pins:
            self.refuse(pins, CUT, START)  # pre-distribution only
            self.assertEqual(pins.current(START), A)
            self.assertIsNone(pins.current(FIRST))
            self.assertEqual(pins.confirm(CUT, FIRST), "installed")
            self.assertEqual(pins.confirm(CUT, FIRST), "duplicate")
            self.assertEqual(pins.saved(), FIRST)
            self.assertEqual(pins.current(FIRST), B)
            self.assertIsNone(pins.current(START))
        with self.assertRaises(ValueError):
            PinBook(self.path, B, 1)
        with self.assertRaises(ValueError):
            PinBook(self.path, A, 2)

    def test_emergency_or_exhaustion_before_delivery(self):
        for why in ("compromise", "retired", "exhausted"):
            veto = replace(VETO, reason=why)
            stop = Register(A, (veto,))
            cut = replace(veto, new=B)
            ready = Register(A, (veto, cut))
            path = self.path.with_name(why)
            with self.subTest(why=why), PinBook(path, A, 1, create=True) as pins:
                self.assertIsNone(pins.current(stop))
                self.assertEqual(pins.confirm(veto, stop), "stopped")
            with PinBook(path, A, 1) as pins:
                self.assertIsNone(pins.current(stop))
                self.assertIsNone(pins.current(START))
                self.refuse(pins, cut, stop)
                self.refuse(pins, cut, None)
                self.assertEqual(pins.confirm(cut, ready), "installed")
                self.assertEqual(pins.current(ready), B)

    def test_wrong_scope_or_missing_authority(self):
        with PinBook(self.path, A, 1) as pins:
            self.assertIsNone(pins.current(None))
            self.refuse(pins, CUT, None)
            self.refuse(pins, replace(CUT, new=C), FIRST)
            for bad in (replace(CUT, app=APP + b"\0"), replace(CUT, context=b"other"),
                        replace(CUT, revision=1), replace(CUT, number=2),
                        replace(CUT, old=C), replace(CUT, reason="compromise"),
                        replace(CUT, new=B[:-1]), replace(CUT, new=A),
                        replace(CUT, new=B[:4] + b"\x01" + B[5:]),
                        replace(CUT, new=B[:133] + U32(6) + B[137:])):
                self.refuse(pins, bad, Register(A, (VETO, bad)))
            self.refuse(pins, CUT, Register(A, (CUT,)))
            self.refuse(pins, CUT, Register(C, FIRST.entries))

    def test_delayed_reader(self):
        with PinBook(self.path, A, 1) as pins:
            self.assertIsNone(pins.current(SECOND))
            self.refuse(pins, CUT, SECOND)
            self.assertEqual(pins.confirm(SECOND.entries[-1], SECOND), "installed")
            self.assertEqual(pins.saved(), SECOND)
            self.assertEqual(pins.current(SECOND), C)
            self.assertIsNone(pins.current(FIRST))

    def test_no_reversal_or_conflicting_successor(self):
        with PinBook(self.path, A, 1) as pins:
            pins.confirm(CUT, FIRST)
            for entries in ((VETO,), (VETO, replace(CUT, new=C)),
                            FIRST.entries + (NEXT, replace(NEXT, new=A))):
                conflict = Register(A, entries)
                self.refuse(pins, entries[-1], conflict)
                self.assertIsNone(pins.current(conflict))
        with PinBook(self.path, A, 1) as pins:
            self.assertEqual(pins.saved(), FIRST)

    def test_interrupt_and_reopen(self):
        for before in (True, False):
            child = multiprocessing.get_context("spawn").Process(
                target=interrupt, args=(self.path, before))
            child.start()
            child.join()
            self.assertEqual(child.exitcode, 41 if before else 42)
            with PinBook(self.path, A, 1) as pins:
                self.assertEqual(pins.saved(), START if before else FIRST)
                self.assertEqual(pins.current(FIRST), None if before else B)
        with PinBook(self.path, A, 1) as pins:
            self.assertEqual(pins.confirm(CUT, FIRST), "duplicate")
            self.assertEqual(pins.saved(), FIRST)


def batch(path, start, count):
    with Publisher(path, token_bytes(64), PROFILE, create=True) as publisher:
        plain = start.to_bytes(32, "big")
        signature = publisher.plain(CONTEXT, plain)
        rows = [publisher.publish(APP, k, (start + k + 1).to_bytes(32, "big"))
                for k in range(count)]
        return History(publisher.pk, APP), plain, signature, rows


class Archives(unittest.TestCase):
    def test_separate_histories(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            old, plain, signature, rows = batch(work / "old", 0, 3)
            new, _, _, successor = batch(work / "new", 4, 1)
            self.assertNotEqual(old.genesis, new.genesis)
            first = new.inspect(successor[0])
            self.assertEqual((first.k, first.before), (0, new.genesis.commitment))
            bridge = old.inspect(rows[1]).skip
            for history in (old, new):
                for prior in (rows[0], rows[2]):
                    self.assertEqual(history.compare(prior, successor[0]), "inconclusive")
            # Replay the same saved bytes under two alternative trustee decisions.
            for reason in ("scheduled", "compromise"):
                veto = Entry(1, old.pk, None, reason)
                cut = replace(veto, new=new.pk)
                register = Register(old.pk, (veto, cut))
                for number in (1, 2):
                    with self.subTest(reason=reason, reader=number):
                        path = work / f"{reason}-{number}"
                        saved = self.read_batch(path, old, rows, bridge, number)
                        self.switch(path, register, number, successor[0], rows[2])
                        with Reader(path, old, archive=True) as reader:
                            self.assertEqual(reader.checkpoint(), saved)
                            self.assertEqual(reader.retained(0), rows[0])
                            self.assertEqual(reader.retained(1), rows[1] if number == 1 else None)
                            self.assertEqual(reader.retained(2), rows[2])
                        self.assertEqual(old.compare(rows[0], rows[2], bridge), "agree")
                        self.assertEqual(verify(old.pk, CONTEXT, plain, signature), (0, 0))

    def read_batch(self, path, old, rows, bridge, number):
        with Reader(path, old, create=True, archive=True) as reader:
            self.assertEqual(reader.receive(rows[0]), "linked")
            if number == 1:
                for row in rows[1:]:
                    self.assertEqual(reader.receive(row, require_full=True), "linked")
            else:
                self.assertEqual(reader.receive(rows[2], bridge), "bridged")
            saved = reader.checkpoint()
        self.assertEqual(saved.head, old.inspect(rows[2]).after)
        self.assertEqual(saved.verified_prefix, 3 if number == 1 else 1)
        self.assertEqual(saved.skipped, () if number == 1 else ((1, 2),))
        return saved

    def switch(self, path, register, number, first, prior):
        book, archive = path.with_suffix(".pins"), path.with_suffix(".new")
        cut = register.entries[-1]
        with PinBook(book, register.initial, number, create=True) as pins:
            self.assertEqual(pins.confirm(cut, None), "refused")
            self.assertEqual(pins.saved(), Register(cut.old))
            self.assertEqual(pins.confirm(cut, register), "installed")
        with PinBook(book, register.initial, number) as pins:
            self.assertEqual(pins.saved().entries[-1].old, cut.old)
            active = History(pins.current(register), APP)
            with Reader(archive, active, create=True, archive=True) as reader:
                self.assertEqual(reader.receive(prior), "invalid")
                self.assertEqual(reader.head, active.genesis)
                self.assertEqual(reader.receive(first, require_full=True), "linked")
            self.assertEqual(pins.confirm(cut, register), "duplicate")
            with Reader(archive, active, archive=True) as reader:
                self.assertEqual(reader.checkpoint().verified_prefix, 1)
                self.assertEqual(reader.retained(0), first)


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    unittest.main(verbosity=2)
