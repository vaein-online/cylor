"""Publish and read history revision 2 in Lean on real signatures. Compare every byte and
every verdict with the Python model. Without a test name, the three short scenarios run.
Add --full for all five, or name one: `test_packages.py Packages.test_intervals`.
`--seed=HEX` repeats the fresh-root scenario with that seed.

    bench = Bench(case, 0x00, seed)                 # storage lives in the bench process
    bench.generate()
    bench.open()
    row = bench.publish(b"ledger", 0, b"first")     # signed, filed, then returned
    desk = bench.reader(bench.history(b"ledger"))   # a Lean reader next to a Python reader
    desk.receive(row)                               # "linked" from both

`publish` checks the package against the Python signer at the next position, verifies it
and compares the stored skip entry. `receive` gives one record to both readers and compares
the verdict, the head, the coverage and the kept conflict evidence. It also counts the XMSS
verifications, so a second attempt under another context would show.
"""
import multiprocessing
import os
from pathlib import Path
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import cylor
from cylor import B, F, MARK, U32, sha512, verify
from history import HEADER, History, Record, index
from history_store import Reader
import test_bridge
import test_history
import test_verify
from test_crypto import SECURITY


EXE = SECURITY / "lean/crypto/.lake/build/bin/checkHistory"
C0 = ("876ba641f84c5c83413bd0f431df6d2786ce68861e22b94ef1bcdf54d057a784"
      "c24fd4f9685254bdf1b5b0a638bd48b0f342809293b1d146b0c59585b2e40a90")
PACKAGE0 = ("24e2b0fcc1625591ee84908a425fbc42c69ecbdaca12b66f6a7846644be157e5"
            "74e8b9e148169c8852f2f1f3075335fe25b4ec8a4f3e88facf1e0382b49d3c51")
C7 = ("b1228b21fcb7a7b8335b7017d46f991298dd425349ebcf02ca7f7f26a14e2480"
      "6844a63ff3116e7b0c9ab238951e02868a4b91875ff157250fcdc80212410317")


def fixture():
    """The public example of cylor-xmss-history.md, signed by the Python model. Its far
    addresses cost half a minute of CPU, so one process builds it once."""
    t = test_history.HistoryTest
    if not hasattr(t, "rows"):
        t.setUpClass()
    return t


def fresh(case):
    """A new root with a random seed. Two applications and plain signatures share one
    allocator. Every storage outcome of a publication is followed by a restart."""
    seed = bytes.fromhex(SEED) if SEED else os.urandom(64)
    print("fresh test root")
    bench = Bench(case, 0x00, seed)
    bench.generate()
    bench.open()
    ledger, invoices = b"ledger", b"invoices"
    h, g = bench.history(ledger), bench.history(invoices)

    # Admission hashes genesis before asking for a signature. Nothing is spent.
    before = bench.stored()
    bench.trip(F(b"history-init-v2", h.root, ledger))
    case.assertEqual(bench.send_publish(ledger, 0, b"a0"), "crashed provider failure")
    case.assertEqual(bench.calls, 0)
    case.assertEqual(bench.send_publish(ledger, 0, b"a0"), "closed")
    case.assertEqual(bench.stored(), before)
    bench.open()
    case.assertIsNone(bench.recover(ledger, 0))

    # One XMSS call signs. One more verifies the signature before the row is filed.
    bench.publish(ledger, 0, b"a0", calls=2)
    note = bench.plain(b"plain context", b"note", calls=1)
    bench.publish(invoices, 0, b"b0")
    bench.publish(ledger, 1, b"a1")
    case.assertEqual([bench.heads[ledger][k].ordinal for k in (1, 2)], [0, 3])
    case.assertEqual(bench.heads[invoices][1].ordinal, 2)

    # A retry returns the stored package. A different document conflicts. Only the
    # next index is signed. None of these reaches the signer.
    before = bench.stored()
    case.assertEqual(bench.send_publish(ledger, 0, b"a0"), bench.rows[ledger][0].package)
    case.assertEqual(bench.send_publish(ledger, 0, b"other"), "conflict")
    case.assertEqual(bench.send_publish(ledger, 5, b"gap"), "refused")
    c = bench.heads[ledger][-1].commitment
    legacy = F(b"history-message-v1", ledger, index(2), c)
    for context in (h.context(2, c), legacy, B(MARK) + B(b"history-message-v2")):
        case.assertEqual(bench.send_plain(context, b"forged"), "refused")
        case.assertEqual(bench.calls, 0)
    case.assertEqual(bench.stored(), before)
    bench.plain(F(b"history-message-v3", ledger, index(2), c), b"another namespace")

    # The row lands and its answer is lost. The publisher closes. After a restart
    # the same request returns the stored package and signs nothing.
    address = bench.address()
    bench.lose("row new", write=1)
    case.assertEqual(bench.send_publish(ledger, 2, b"a2"), "storage-error")
    case.assertEqual(bench.send_publish(ledger, 2, b"a2"), "closed")
    case.assertEqual(bench.recover(ledger, 2), "closed")
    bench.spent()
    bench.open()
    saved = bench.recover(ledger, 2)
    case.assertEqual(bench.send_publish(ledger, 2, b"a2"), saved[0])
    case.assertEqual(bench.calls, 0)
    bench.filed(ledger, 2, b"a2", saved, address)

    # The row is lost with its answer. Its position stays spent and its signature
    # was never returned. The retry signs at the next position.
    bench.lose("row old", write=1)
    case.assertEqual(bench.send_publish(ledger, 3, b"a3"), "storage-error")
    bench.spent()
    bench.open()
    case.assertIsNone(bench.recover(ledger, 3))
    bench.publish(ledger, 3, b"a3")

    # The rows cannot be read. The publisher closes before anything is reserved.
    before = bench.stored()
    bench.ask("lose", "view")
    case.assertTrue(bench.send_publish(invoices, 1, b"b1").startswith("crashed"))
    case.assertEqual(bench.send_publish(invoices, 1, b"b1"), "closed")
    case.assertEqual(bench.stored(), before)
    bench.open()
    bench.ask("lose", "view")
    case.assertTrue(bench.recover(invoices, 0).startswith("crashed"))
    case.assertEqual(bench.send_plain(b"after a failed read", b"x"), "closed")
    bench.open()

    # The reservation lands and its answer is lost, then neither arrives.
    bench.lose("new", write=1)
    case.assertEqual(bench.send_publish(invoices, 1, b"b1"), "storage-error")
    case.assertEqual(bench.calls, 0)
    bench.spent()
    bench.open()
    bench.lose("old", write=1)
    case.assertEqual(bench.send_publish(invoices, 1, b"b1"), "storage-error")
    bench.open()
    bench.publish(invoices, 1, b"b1")

    # Another owner takes the root between the signature and its row.
    bench.lose("row owner", write=1)
    case.assertEqual(bench.send_publish(ledger, 4, b"a4"), "lost-ownership")
    case.assertEqual(bench.send_publish(ledger, 4, b"a4"), "closed")
    bench.spent()
    old = bench.open()
    case.assertIsNone(bench.recover(ledger, 4))
    bench.publish(ledger, 4, b"a4")

    # A replaced owner still answers a retry from the committed rows. Its next
    # new record stops at the first write.
    bench.open()
    bench.use(old)
    before = bench.stored()
    case.assertEqual(bench.send_publish(ledger, 4, b"a4"), bench.rows[ledger][4].package)
    case.assertEqual(bench.send_publish(ledger, 5, b"a5"), "lost-ownership")
    case.assertEqual(bench.stored(), before)
    bench.use(bench.session)

    # Randomization is the caller's. The publisher signs the bytes that it is given,
    # so a retry needs the same bytes.
    random, body = os.urandom(32), b"low entropy"
    wrapped = F(b"history-randomized-v2", random, body)
    case.assertEqual(bench.ask("randomized", random.hex(), body.hex()), [wrapped.hex()])
    bench.publish(invoices, 2, wrapped)
    case.assertEqual(bench.send_publish(invoices, 2, wrapped), bench.rows[invoices][2].package)
    again = F(b"history-randomized-v2", os.urandom(32), body)
    case.assertEqual(bench.send_publish(invoices, 2, again), "conflict")

    # One request at a time. While a row is being filed, the same publisher
    # refuses to publish, to sign and to read.
    bench.ask("overlap", x(invoices), 3, x(b"early"))
    bench.publish(ledger, 5, b"a5")
    case.assertEqual(bench.ask("echo"), ["closed", "closed", "closed"])
    # Two threads read at once, 100,000 times each. Some reads are refused. The
    # publisher still answers afterwards: taking it is one atomic exchange.
    case.assertEqual(bench.ask("race", "publisher", x(ledger), 100000)[-1], "open")

    case.assertEqual([head.ordinal for head in bench.heads[ledger][1:]], [0, 3, 5, 7, 11, 13])
    case.assertEqual([head.ordinal for head in bench.heads[invoices][1:]], [2, 9, 12])
    case.assertEqual(bench.stored()[1], [14])

    # Fail the commitment after signing and verification. The publisher releases
    # no package, and the next owner signs the same request at the next position.
    context = h.context(6, bench.heads[ledger][-1].commitment)
    bench.trip(F(b"history-step-v2", h.root, cylor.path(bench.address()), context,
                 h.digest(context, b"a6")))
    case.assertEqual(bench.send_publish(ledger, 6, b"a6"), "crashed provider failure")
    case.assertEqual(bench.calls, 2)
    case.assertEqual(bench.send_publish(ledger, 6, b"a6"), "closed")
    case.assertEqual(bench.stored()[1], [15])
    bench.spent()
    bench.open()
    case.assertIsNone(bench.recover(ledger, 6))
    row = bench.publish(ledger, 6, b"a6", calls=2)

    # A failed retry digest must not return a stored package or a conflict.
    before = bench.stored()
    bench.trip(F(b"history-document-v2", h.root, context, b"a6"))
    case.assertEqual(bench.send_publish(ledger, 6, b"a6"), "crashed provider failure")
    case.assertEqual(bench.calls, 0)
    case.assertEqual(bench.stored(), before)
    case.assertEqual(bench.recover(ledger, 6), "closed")
    bench.open()
    case.assertEqual(bench.send_publish(ledger, 6, b"a6"), row.package)
    case.assertEqual(bench.calls, 0)

    # Disturb only the second XMSS message hash, when verifying the released
    # signature. Nothing may be filed, even though the position stays spent.
    case.assertEqual(bench.ask("spoil", "verification"), ["armed"])
    case.assertEqual(bench.send_publish(invoices, 3, b"b3"),
                     "failed signature does not verify at its reserved address")
    case.assertEqual(bench.calls, 2)
    case.assertEqual(bench.recover(invoices, 3), "closed")
    bench.spent()
    bench.open()
    case.assertEqual(bench.stored()[1], [bench.position])
    case.assertIsNone(bench.recover(invoices, 3))
    bench.publish(invoices, 3, b"b3", calls=2)
    bench.audit()

    # Readers of the ledger. The other application's records are not its records.
    rows, skips = bench.rows[ledger], bench.skips[ledger]
    full = bench.reader(h)
    for row in rows:
        case.assertEqual(full.receive(row, full=True), "linked")
    case.assertEqual(full.receive(bench.rows[invoices][0]), "invalid")
    brief = bench.reader(h)
    case.assertEqual(brief.receive(rows[0]), "linked")
    case.assertEqual(brief.receive(rows[3]), "gap")
    case.assertEqual(brief.receive(rows[3], skips[1] + skips[2], full=True), "incomplete")
    case.assertEqual(brief.receive(rows[3], skips[1] + skips[2]), "bridged")
    case.assertEqual(brief.receive(rows[4], full=True), "incomplete")
    late = bench.reader(h)
    case.assertEqual(late.receive(rows[2]), "authentic")
    case.assertEqual(late.receive(rows[2], adopt=True), "adopted")
    case.assertEqual(late.receive(rows[4], skips[3]), "bridged")

    # An unconfirmed save closes the reader. After a restart its head is what the
    # shelf holds: the old one if the write was lost, the new one if it landed.
    # Every kept record is authenticated again.
    brief.fail("lost")
    case.assertEqual(brief.send(rows[4]), "storage-error")
    case.assertEqual(bench.ask("state", brief.n), ["closed", "1"])
    case.assertEqual(brief.send(rows[4]), "closed")
    case.assertEqual(bench.calls, 0)
    case.assertTrue(brief.restart())
    case.assertEqual(brief.head(), bench.heads[ledger][4])
    brief.fail("landed")
    case.assertEqual(brief.send(rows[4]), "storage-error")
    case.assertEqual(bench.ask("state", brief.n), ["closed", "1"])
    case.assertEqual(brief.send(rows[4]), "closed")
    case.assertEqual(bench.calls, 0)
    brief.python.receive(rows[4])
    case.assertTrue(brief.restart())
    case.assertEqual(brief.head(), bench.heads[ledger][5])

    # A shelf that holds a reader never gets a new one, and it reopens only under
    # the scope that it was created with.
    case.assertEqual(bench.ask("again", brief.n, h.pk.hex(), x(h.app), 0), ["none"])
    case.assertFalse(brief.restart(g))
    case.assertFalse(brief.restart(archive=True))
    case.assertTrue(brief.restart())
    case.assertEqual(bench.compare(h, rows[0], rows[1]), "agree")
    case.assertEqual(bench.compare(h, rows[0], rows[3]), "inconclusive")
    case.assertEqual(bench.compare(h, rows[0], rows[3], skips[1] + skips[2]), "agree")

    # The model holds the same seed, so it can sign what this publisher never
    # would: a second record 1 and a record under the first draft's context.
    c = bench.heads[ledger][1].commitment
    other = Record(b"alternate",
                   index(1) + c + bench.model.sign_at((400,), h.context(1, c), b"alternate"))
    case.assertEqual(bench.compare(h, rows[1], other), "conflict")
    case.assertEqual(full.receive(other), "old")
    twin = bench.reader(h, archive=True)
    for row in rows[:3]:
        twin.receive(row)
    # Rejection leaves the write fault pending. An unconfirmed evidence
    # append leaves the reader open whether or not the tuple landed.
    twin.fail("lost")
    case.assertEqual(twin.receive(rows[1]), "stale")
    case.assertEqual(twin.send(other), "storage-error")
    twin.check()
    twin.fail("landed")
    case.assertEqual(twin.send(other), "storage-error")
    case.assertEqual(twin.python.receive(other), "conflict")
    twin.check()
    case.assertTrue(twin.restart())
    case.assertEqual(twin.receive(other), "conflict")

    # No second way in. A signature that verifies as ordinary v3, wrapped as a
    # package, is verified once under the revision 2 context and refused.
    legacy = F(b"history-message-v1", ledger, index(1), c)
    old = bench.model.sign_at((401,), legacy, b"old")
    for context, document, signature in ((b"plain context", b"note", note), (legacy, b"old", old)):
        bench.refused(h, Record(document, index(1) + c + signature), context, rows[0])


def intervals(case):
    """All 28 intervals of the public example: a Lean reader that holds records 0 to
    n - 1 receives record k. Every signature is verified by `V3.verify`."""
    t = fixture()
    bench, h = Bench(case, 0x22, bytes(64)), t.h
    rows, skips, heads = t.rows, t.skips, t.heads
    for k, row in enumerate(rows):
        for n in range(k + 1):
            with case.subTest(k=k, n=n):
                data = b"".join(skips[n:k])
                desk = bench.reader(h)
                for prior in rows[:n]:
                    case.assertEqual(desk.receive(prior), "linked")
                if k > n:
                    case.assertEqual(desk.receive(row), "gap" if n else "authentic")
                    case.assertEqual(desk.receive(row, data, full=True), "incomplete")
                    case.assertEqual(desk.head(), heads[n])
                case.assertEqual(desk.receive(row, data), "bridged" if k > n else "linked")
                case.assertEqual(desk.head(), heads[k + 1])


def public(case):
    """The public example, read by Lean. Every signature is verified by `V3.verify`."""
    t = fixture()
    bench, h = Bench(case, 0x22, bytes(64)), t.h
    rows, skips, heads = t.rows, t.skips, t.heads
    case.assertEqual((heads[0].commitment.hex(), sha512(rows[0].package).hex(),
                      heads[7].commitment.hex()), (C0, PACKAGE0, C7))

    # Alice, Ben and a new reader end at the same head with different coverage.
    alice, ben, new = bench.reader(h), bench.reader(h), bench.reader(h)
    for row in rows:
        alice.receive(row, full=True)
    for row in rows[:4]:
        ben.receive(row)
    case.assertEqual(ben.receive(rows[6], skips[4] + skips[5]), "bridged")
    case.assertEqual(new.receive(rows[6], adopt=True), "adopted")
    case.assertEqual([desk.head() for desk in (alice, ben, new)], [heads[7]] * 3)
    case.assertEqual([desk.coverage() for desk in (alice, ben, new)],
                     [(7, True, None, ()), (4, False, None, ((4, 6),)), (0, False, 6, ())])

    # One thread offers a malformed record and another reads the checkpoint, 100,000
    # times each. Some requests are refused. The reader still answers afterwards.
    junk = bench.record(Record(b"junk", b"\0"))
    case.assertEqual(bench.ask("race", "reader", ben.n, junk, 100000)[-1], "open")
    case.assertEqual((ben.head(), ben.coverage()), (heads[7], (4, False, None, ((4, 6),))))

    # Adoption, later bridges and a restart. Old coverage is never improved.
    desk = bench.reader(h)
    case.assertEqual(desk.receive(rows[1]), "authentic")
    case.assertEqual(desk.receive(rows[1], adopt=True, full=True), "incomplete")
    case.assertEqual(desk.receive(rows[1], adopt=True), "adopted")
    case.assertEqual(desk.receive(rows[3], adopt=True), "adoption_error")
    case.assertEqual(desk.receive(rows[3], skips[2]), "bridged")
    case.assertEqual(desk.receive(rows[5], skips[4]), "bridged")
    case.assertTrue(desk.restart())
    case.assertEqual(desk.receive(rows[6], full=True), "incomplete")
    case.assertEqual(desk.receive(rows[6]), "linked")
    case.assertEqual(desk.coverage(), (0, False, 1, ((2, 3), (4, 5))))
    case.assertEqual(desk.receive(rows[4]), "old")
    case.assertFalse(desk.restart(History(h.pk, b"unrelated")))

    # Two records for one index. An archive keeps the evidence for older ones too.
    desk = bench.reader(h, archive=True)
    for row in rows[:4]:
        case.assertEqual(desk.receive(row, full=True), "linked")
    case.assertEqual(desk.receive(rows[3]), "stale")
    case.assertEqual(desk.receive(t.other3), "conflict")
    case.assertEqual(desk.receive(t.other4), "conflict")
    case.assertEqual(desk.receive(rows[4]), "linked")
    case.assertEqual(desk.receive(t.other3), "conflict")
    case.assertEqual(desk.receive(rows[3]), "stale")
    case.assertTrue(desk.restart())
    case.assertEqual(desk.replay(), 3)
    case.assertFalse(desk.restart(archive=False))

    # Bridge bytes, and conflicts in the order of physical positions.
    desk = bench.reader(h)
    for row in rows[:4]:
        desk.receive(row)
    good = skips[4] + skips[5]
    for malformed in (b"", good[:-1], good + b"!", U32(h.width) + good[4:]):
        case.assertEqual(desk.receive(rows[6], malformed), "bad_bridge")
    case.assertEqual(desk.receive(rows[6], skips[5] + skips[4]), "gap")
    case.assertEqual(desk.receive(rows[6], good), "bridged")
    case.assertEqual(desk.receive(t.next8), "gap")
    case.assertEqual(desk.receive(t.next8, h.inspect(t.lower).skip), "conflict")
    case.assertEqual(desk.receive(t.too_close), "conflict")
    case.assertEqual(desk.receive(t.lower), "conflict")
    case.assertEqual(desk.head(), heads[7])
    case.assertEqual(desk.replay(), 3)

    # On copies of the same shelf, fail one digest call and compare the
    # entire result and shelf one call past the end. The ordinary deliveries
    # below must move the head and store evidence, respectively.
    desk = bench.reader(h, archive=True)
    case.assertEqual(desk.receive(rows[0]), "linked")
    across = b"".join(skips[1:6])
    disorder = h.inspect(t.lower).skip
    left, right = bench.record(rows[6]), bench.record(t.next8)
    verdict, delivery = bench.ask("digests", "receive", desk.n, left, across.hex())
    case.assertEqual(verdict, "bridged")
    case.assertEqual(desk.receive(rows[6], across), "bridged")
    case.assertEqual(desk.head(), heads[7])
    verdict, comparison = bench.ask("digests", "compare", desk.n, left, right, disorder.hex())
    case.assertEqual(verdict, "conflict")
    verdict, conflict = bench.ask("digests", "receive", desk.n, right, disorder.hex())
    case.assertEqual(verdict, "conflict")
    case.assertEqual(desk.receive(t.next8, disorder), "conflict")
    case.assertEqual(len(desk.evidence()), 1)
    case.assertEqual(desk.kept(), 2)
    verdict, restart = bench.ask("digests", "restart", desk.n)
    case.assertEqual(verdict, "reopened")
    case.assertTrue(desk.restart())
    print(f"PASS  one failed digest call, no writes or moved checkpoint. "
          f"Calls tried within runs of {comparison} (compare), {delivery} (bridge), "
          f"{conflict} (conflict), {restart} (restart)")

    # Comparison without a reader. Unverifiable or unlinked records decide nothing.
    a, b, c = rows[3], rows[4], rows[6]
    for left, right, bridge, expected in [
            (a, a, None, "agree"), (a, b, None, "agree"), (a, t.other3, None, "conflict"),
            (a, t.other4, None, "conflict"), (a, t.other4, good, "conflict"),
            (a, c, None, "inconclusive"), (c, a, good, "agree"),
            (a, c, good[1:], "inconclusive"), (t.other3, c, good, "inconclusive"),
            (a, t.legacy, None, "inconclusive"), (a, t.impossible, None, "inconclusive"),
            (c, t.next8, h.inspect(t.lower).skip, "conflict")]:
        case.assertEqual(bench.compare(h, left, right, bridge), expected)

    # Packages that are not records of this history.
    desk = bench.reader(h)
    m, p = c.document, c.package
    for row in (t.wrong_init, Record(m, p + b"!"), Record(m, p[:-1]), Record(m + b"!", p),
                Record(m, index(5) + p[48:]), Record(m, p[:48] + bytes(64) + p[HEADER:])):
        case.assertEqual(desk.receive(row), "invalid")
    case.assertEqual(desk.receive(t.impossible), "impossible")
    case.assertEqual(desk.head(), h.genesis)
    bench.refused(h, t.legacy, F(b"history-message-v1", h.app, index(1), heads[1].commitment),
                  rows[0])


def deep(case):
    """Long walks run as loops. The bench gets a 256 KiB stack. A record at the last
    of 8,192 positions needs that many link hashes, and a bridge one step per entry.
    With --full the last of 65,536 positions and a bridge over 60,000 records follow."""
    def bridge(count, end):
        entries, c = [], t.heads[1].commitment
        for k in range(1, count + 1):
            address = cylor.path((0, *divmod(k, h.width)))
            digest = cylor.sha3_512(b"claim" + index(k))
            entries.append(address + digest)
            c = h.step(address, h.context(k, c), digest)
        k = count + 1
        signature = t.signer.sign_at(end, h.context(k, c), b"long", allow_reuse=True)
        return Record(b"long", index(k) + c + signature), b"".join(entries)

    for profile, position in [(0x04, 8191)] + [(0x07, 65535)] * FULL:
        with case.subTest(position=position):
            key, *_ = test_verify.single_path(profile, (position,))
            far = History(key, b"deep")
            c = far.genesis.commitment
            *_, signature = test_verify.single_path(
                profile, (position,), far.context(0, c), b"last position")
            bench = Bench(case, profile, bytes(64), stack=1 << 18)
            desk = bench.reader(far)
            last = Record(b"last position", index(0) + c + signature)
            case.assertEqual(desk.receive(last), "linked")
            case.assertEqual(desk.head().ordinal, position)
            case.assertTrue(desk.restart())
            case.assertEqual(desk.head().ordinal, position)
            case.assertEqual(bench.compare(far, last, last), "agree")
            bench.close()

    t = fixture()
    h = t.h
    for count, end, stack in [(4000, (0, 1, 2047), 1 << 18)] + [(60000, (0, 30, 0), None)] * FULL:
        with case.subTest(count=count):
            row, data = bridge(count, end)
            bench = Bench(case, 0x22, bytes(64), stack=stack)
            desk = bench.reader(h)
            case.assertEqual(desk.receive(t.rows[0]), "linked")
            case.assertEqual(desk.receive(row, data), "bridged")
            case.assertEqual(desk.coverage(), (1, False, None, ((1, count + 1),)))
            case.assertEqual(bench.compare(h, t.rows[0], row, data), "agree")
            bench.close()


def vector(case):
    """Lean publishes the public example itself. Every package, commitment and skip
    entry must be the Python model's. Far positions are reached by burning."""
    t = fixture()
    seed = sha512(b"Cylor history revision 2 public example")
    bench, app = Bench(case, 0x22, seed), test_history.APP
    bench.generate(t.signer)
    bench.open()
    bench.publish(app, 0, b"record 0", calls=6)     # two certificates, the record, one check
    bench.publish(app, 1, b"record 1", calls=4)
    bench.skip(1021)
    bench.publish(app, 2, b"record 2")
    bench.publish(app, 3, b"record 3")              # the slot's second XMSS key
    bench.skip(1022)
    bench.publish(app, 4, b"record 4")
    bench.publish(app, 5, b"record 5", calls=5)     # a new bottom slot
    bench.plain(b"between records", b"not a record")
    bench.publish(app, 6, b"record 6")
    case.assertEqual(bench.rows[app], t.rows)
    case.assertEqual(bench.heads[app], t.heads)
    case.assertEqual(bench.skips[app], t.skips)
    case.assertEqual([t.h.ordinal(a) for a in test_history.ADDRESSES],
                     [head.ordinal for head in bench.heads[app][1:]])
    case.assertEqual((bench.heads[app][0].commitment.hex(), sha512(bench.rows[app][0].package).hex(),
                      bench.heads[app][7].commitment.hex()), (C0, PACKAGE0, C7))
    case.assertEqual(bench.stored()[1], [0, 1, 3])
    bench.audit()


# `make crypto` runs the three short scenarios. One of them, `fresh`, builds a tree in Lean.
# `make packages` passes --full for all five, and for a bridge over 60,000 records.
FULL = "--full" in sys.argv
SEED = next((a.split("=")[1] for a in sys.argv if a.startswith("--seed=")), None)
SCENARIOS = [fresh, intervals, public, deep, vector]
SHORT = [fresh, public, deep]


# ---------------------------------------------------------------- plumbing --
def x(data):
    return data.hex() or "-"


def proof(bridge):
    """No bridge is not a bridge of no bytes."""
    return "-" if bridge is None else bridge.hex() or "."


class Bench:
    """One Lean bench process. After `generate`, also an independent Python signer for the
    same seed, and the rows, heads and skip entries of what was published."""

    def __init__(self, case, profile, seed, stack=None):
        """`stack` limits the bench's stack in bytes."""
        self.case, self.profile, self.seed = case, profile, seed
        self.depth, self.width = cylor.decode_profile(profile)[:2]
        self.records, self.calls = {}, 0
        tmp = TemporaryDirectory()
        case.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        limit = stack and (lambda: resource.setrlimit(resource.RLIMIT_STACK, (stack, stack)))
        self.process = subprocess.Popen(
            [EXE, str(profile), seed.hex()], text=True, preexec_fn=limit,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        case.addCleanup(self.close)

    def close(self):
        self.process.kill()
        self.process.communicate()

    def send(self, *words):
        self.process.stdin.write(" ".join(map(str, words)) + "\n")
        self.process.stdin.flush()

    def ask(self, *words):
        """Returns the reply. `calls` then holds its number of XMSS message hashes."""
        if words:
            self.send(*words)
        line = self.process.stdout.readline()
        if not line:
            raise AssertionError(self.process.stderr.read())
        calls, *reply = line.split()
        self.calls = int(calls)
        return reply

    # ------------------------------------------------------------ publisher --
    def generate(self, model=None):
        """`model` is a Python signer for the same seed that already has its trees."""
        self.send("generate")       # Lean builds the root's trees while Python builds its own.
        self.model = model or cylor.Signer(self.seed, self.profile)
        self.pk = self.model.PK
        self.case.assertEqual(self.ask(), ["key", self.pk.hex()])
        self.histories, self.rows, self.heads, self.skips = {}, {}, {}, {}
        self.position = 0

    def history(self, app):
        if app not in self.histories:
            h = self.histories[app] = History(self.pk, app)
            self.rows[app], self.heads[app], self.skips[app] = [], [h.genesis], []
        return self.histories[app]

    def open(self):
        """Start a new owner and send the next requests to it. Returns its number."""
        kind, _, session = self.ask("open")
        self.case.assertEqual(kind, "opened")
        self.session = session
        return session

    def use(self, session):
        self.ask("use", session)

    def trip(self, frame):
        """Fail one SHA3-512 call on this exact input."""
        self.case.assertEqual(self.ask("trip", frame.hex()), ["armed"])

    def lose(self, what, write):
        """Disturb an upcoming write of the branch, or of a row with "row ...". "old": the
        write and its answer are lost. "new": the write lands and its answer is lost.
        "owner": another owner acquires the root first."""
        self.ask("lose", what, write)

    def skip(self, count):
        """Spend the next positions as lost reservations and open a new owner."""
        self.case.assertEqual(self.ask("skip", count), ["skipped", str(count)])
        self.position += count

    def spent(self):
        """A position was reserved and no signature for it was returned."""
        self.position += 1

    def address(self):
        o, b, d = self.position, self.width, self.depth
        return tuple((o // b ** (d - 1 - k)) % b for k in range(d))

    def stored(self):
        """The generation, then the active child at each level followed by the next
        position of the deepest slot."""
        _, generation, frontier = self.ask("stored")
        return int(generation), [int(i) for i in frontier.split("/")]

    def recover(self, app, k):
        """The committed package and skip entry, None, or "closed"."""
        reply = self.ask("recover", x(app), k)
        if reply[0] != "row":
            return None if reply == ["none"] else " ".join(reply)
        return tuple(bytes.fromhex(part) for part in reply[1:])

    def send_publish(self, app, k, document):
        """The package, or the reply in words."""
        reply = self.ask("publish", x(app), k, x(document))
        return bytes.fromhex(reply[1]) if reply[0] == "package" else " ".join(reply)

    def send_plain(self, context, document):
        reply = self.ask("plain", x(context), x(document))
        return bytes.fromhex(reply[1]) if reply[0] == "signature" else " ".join(reply)

    def filed(self, app, k, document, saved, address):
        """Note a committed record. Its package is the Python signer's at `address`, under
        the context of the application's head. The Python reader authenticates it and
        finds that address. The stored skip entry follows from the package."""
        h = self.history(app)
        package, skip = saved
        c = self.heads[app][-1].commitment
        self.case.assertEqual(k, len(self.rows[app]))
        signature = self.model.sign_at(address, h.context(k, c), document, allow_reuse=True)
        self.case.assertEqual(package, index(k) + c + signature)
        row = Record(document, package)
        entry = h.inspect(row)
        self.case.assertEqual(entry.after.ordinal, h.ordinal(address))
        self.case.assertEqual(skip, entry.skip)
        self.rows[app].append(row)
        self.heads[app].append(entry.after)
        self.skips[app].append(skip)
        return row

    def publish(self, app, k, document, calls=None):
        """Publish the next record, at the next position."""
        address = self.address()
        package = self.send_publish(app, k, document)
        if calls is not None:
            self.case.assertEqual(self.calls, calls)
        self.case.assertIsInstance(package, bytes, package)
        self.position += 1
        saved = self.recover(app, k)
        self.case.assertEqual(package, saved[0])
        return self.filed(app, k, document, saved, address)

    def plain(self, context, document, calls=None):
        """An ordinary v3 signature at the next position of the same allocator."""
        address = self.address()
        signature = self.send_plain(context, document)
        if calls is not None:
            self.case.assertEqual(self.calls, calls)
        self.case.assertIsInstance(signature, bytes, signature)
        self.position += 1
        self.case.assertEqual(signature,
                              self.model.sign_at(address, context, document, allow_reuse=True))
        self.case.assertEqual(verify(self.pk, context, document, signature), address)
        return signature

    def audit(self):
        """Replay the run on the proven publisher and on the proven signer machine."""
        self.case.assertEqual(self.ask("audit")[:2], ["audit", "ok"])

    # --------------------------------------------------------------- reader --
    def record(self, row):
        if row not in self.records:
            (_, name) = self.ask("record", x(row.document), row.package.hex())
            self.records[row] = name
        return self.records[row]

    def reader(self, h, archive=False):
        return Desk(self, h, archive)

    def tuple(self, text):
        """A conflict tuple as the bench prints it."""
        first, second, bridge = text.split(":")
        rows = {name: row for row, name in self.records.items()}
        return (rows[first], rows[second],
                None if bridge == "-" else b"" if bridge == "." else bytes.fromhex(bridge))

    def compare(self, h, left, right, bridge=None):
        """Lean and Python must agree, in either order of the two records. A conflict
        comes with a tuple that gives the same verdict when it is compared again."""
        args = ["compare", h.pk.hex(), x(h.app)]
        kind, *evidence = self.ask(*args, self.record(left), self.record(right), proof(bridge))
        self.case.assertLessEqual(self.calls, 2 * self.depth)
        self.case.assertEqual(kind, h.compare(left, right, bridge))
        swapped = self.ask(*args, self.record(right), self.record(left), proof(bridge))
        self.case.assertEqual(swapped[0], kind)
        if kind == "conflict":
            a, b, kept = self.tuple(evidence[0])
            self.case.assertEqual((a, b), (left, right))
            self.case.assertEqual(self.ask(*args, self.record(a), self.record(b), proof(kept)),
                                  [kind, *evidence])
            self.case.assertEqual(h.compare(a, b, kept), "conflict")
        return kind

    def refused(self, h, wrapped, context, valid):
        """`wrapped` carries a signature that is valid v3 under `context`, which is not the
        revision 2 context of its header. A reader verifies it once, under the revision 2
        context alone, and refuses. A comparison with a `valid` record decides nothing."""
        m, p = wrapped.document, wrapped.package
        k, before = int.from_bytes(p[:48], "big"), p[48:HEADER]
        address = verify(h.pk, context, m, p[HEADER:])
        self.case.assertIsNotNone(address)
        levels = ["of", str(self.depth)]
        self.case.assertEqual(self.ask("verify", h.pk.hex(), x(context), x(m), p[HEADER:].hex()),
                              ["address", "/".join(map(str, address))])
        self.case.assertEqual(self.ask("hashed", context.hex()), ["hashed", "1", *levels])
        desk = self.reader(h)
        for flags in "-", "a", "f":
            self.case.assertEqual(desk.send(wrapped, None, flags), "invalid")
            self.case.assertEqual(self.calls, self.depth)
            self.case.assertEqual(self.ask("hashed", context.hex()), ["hashed", "0", *levels])
            self.case.assertEqual(self.ask("hashed", h.context(k, before).hex()),
                                  ["hashed", "1", *levels])
        self.case.assertEqual(desk.receive(wrapped), "invalid")
        self.case.assertEqual(desk.head(), h.genesis)
        self.case.assertEqual(self.compare(h, valid, wrapped), "inconclusive")


class Desk:
    """One Lean reader and one Python reader that receive the same records."""

    def __init__(self, bench, h, archive):
        self.bench, self.case, self.h, self.archive = bench, bench.case, h, archive
        kind, self.n = bench.ask("reader", h.pk.hex(), x(h.app), int(archive))
        self.case.assertEqual(kind, "reader")
        self.db = bench.directory / f"reader-{self.n}"
        self.python = Reader(self.db, h, create=True, archive=archive)
        self.case.addCleanup(lambda: self.python and self.python.db.close())

    def send(self, row, bridge=None, flags="-"):
        """Lean alone. Returns its verdict."""
        (verdict,) = self.bench.ask("receive", self.n, self.bench.record(row), proof(bridge), flags)
        return verdict

    def receive(self, row, bridge=None, *, adopt=False, full=False):
        """Both readers. One record costs at most one `V3.verify`, which is one XMSS
        verification per level. Every verdict but `invalid` needs all of them."""
        lean = self.send(row, bridge, "a" * adopt + "f" * full or "-")
        calls = self.bench.calls
        try:
            python = self.python.receive(row, bridge, adopt=adopt, require_full=full)
        except ValueError:
            python = "adoption_error"
        self.case.assertEqual(lean, python)
        self.case.assertLessEqual(calls, self.bench.depth)
        if lean != "invalid":
            self.case.assertEqual(calls, self.bench.depth)
        self.check()
        return lean

    def kept(self):
        """The number of records on the Lean shelf, also when the reader is closed."""
        return int(self.bench.ask("state", self.n)[-1])

    def state(self):
        kind, count, commitment, following, prefix, complete, adopted, skipped, kept = \
            self.bench.ask("state", self.n)
        self.case.assertEqual(kind, "state")
        ranges = () if skipped == "-" else tuple(
            tuple(map(int, item.split(":"))) for item in skipped.split(","))
        return (test_history.Head(int(count), bytes.fromhex(commitment), int(following) - 1),
                (int(prefix), complete == "1", None if adopted == "-" else int(adopted), ranges),
                int(kept))

    def head(self):
        return self.state()[0]

    def coverage(self):
        """The verified prefix, whether it reaches the head, the adopted index and the
        skipped ranges."""
        return self.state()[1]

    def evidence(self):
        return self.bench.ask("evidence", self.n)[1:]

    def check(self):
        """The head, the coverage and the kept conflict tuples are the Python reader's."""
        cp = self.python.checkpoint()
        head, coverage, _ = self.state()
        self.case.assertEqual(head, cp.head)
        self.case.assertEqual(coverage, (cp.verified_prefix, cp.complete, cp.adopted_at, cp.skipped))
        self.case.assertEqual(self.evidence(), [
            f"{self.bench.record(a)}:{self.bench.record(b)}:{proof(bridge)}"
            for a, b, bridge in self.python.conflicts()])

    def fail(self, kind):
        """The Lean reader's next write is not confirmed. It is "lost" or it "landed"."""
        self.bench.ask("fail", self.n, kind)

    def restart(self, h=None, archive=None):
        """Restart both readers from what they stored, under the scope given now. Returns
        whether there is a reader. Every kept record is verified again."""
        h, archive = h or self.h, self.archive if archive is None else archive
        if self.python:
            self.python.db.close()
        kept = self.kept()
        (lean,) = self.bench.ask("reopen", self.n, h.pk.hex(), x(h.app), int(archive))
        calls = self.bench.calls
        try:
            self.python = Reader(self.db, h, archive=archive)
        except ValueError:
            self.python = None
        self.case.assertEqual(lean, "reopened" if self.python else "none")
        if self.python:
            self.case.assertEqual(calls, kept * self.bench.depth)
            self.check()
        return self.python is not None

    def replay(self):
        """Every kept tuple reproduces its conflict in Lean and in Python. Returns
        their number."""
        tuples = [self.bench.tuple(text) for text in self.evidence()]
        for first, second, bridge in tuples:
            self.case.assertEqual(self.bench.compare(self.h, first, second, bridge), "conflict")
        return len(tuples)


class Packages(unittest.TestCase):
    pass


for scenario in SCENARIOS:
    setattr(Packages, f"test_{scenario.__name__}", scenario)


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    if "--bridges" in sys.argv:
        # The bridge cases use the same public fixture. One process builds it once.
        with TemporaryDirectory() as work:
            test_bridge.check(Path(work))
    argv = [a for a in sys.argv if a not in ("--full", "--bridges")
            and not a.startswith("--seed=")]
    # With no test named and no -k filter: the seeded scenario if a seed came, else
    # everything with --full, else the short ones.
    if all(a.startswith("-") and not a.startswith("-k") for a in argv[1:]):
        default = [fresh] if SEED and not FULL else [] if FULL else SHORT
        argv += [f"Packages.test_{scenario.__name__}" for scenario in default]
    unittest.main(argv=argv)
