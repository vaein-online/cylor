"""Disposable document pilot. Run with make -C security pilot, in Podman only."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from copy import copy
from dataclasses import replace
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import time
import unittest

import cylor_v1 as api
from history_store import Reader
import pilot
import postgres_accounts as peer
from postgres_drill import APP, FLAGS, Drill, DrillPrimary, binary, document, processes
from postgres_witness import digest, load, save, snapshot
from succession import CONTEXT, Entry, PinBook, Register, schedule
from test_crypto import SECURITY
from test_postgres import FACTS, line

REF = SECURITY / "lean/crypto/.lake/build/bin/cylorRef"
CG = Path("/sys/fs/cgroup")
GIB = 1 << 30


class Primary(DrillPrimary):
    databases = ("cylor", "successor")


class Resources:
    """One cgroup for both scenarios. Include workers, PostgreSQL and offline checks."""

    def __init__(self):
        self.max_request = self.rss = self.local = self.wal = self.evidence = self.backup = 0
        self.free = shutil.disk_usage("/tmp").free
        self.samples = 0
        self.exports = []

    def sample(self, cluster):
        self.free = min(self.free, shutil.disk_usage(cluster.base).free)
        if self.free < GIB:
            raise RuntimeError("stop below 1 GiB free")

        def used(path):
            return int(subprocess.check_output(["du", "-sk", path]).split()[0])

        backup = cluster.base / "backup"
        physical = used(backup) if backup.exists() else 0
        evidence = sum(map(used, self.exports))
        self.backup = max(self.backup, physical)
        self.evidence = max(self.evidence, evidence)
        self.wal = max(self.wal, used(cluster.data / "pg_wal"))
        self.local = max(self.local, used(cluster.base.parent) - physical - evidence)
        self.samples += 1

    def signer(self, pid):
        status = dict(row.split(":", 1) for row in Path(f"/proc/{pid}/status").read_text().splitlines())
        self.rss = max(self.rss, int(status["VmHWM"].split()[0]))
        if self.rss > 2 * GIB // 1024:
            raise RuntimeError("service RSS over 2 GiB")

    def request(self, start):
        elapsed = time.monotonic() - start
        self.max_request = max(self.max_request, elapsed)
        if elapsed > 120:
            raise RuntimeError("request over 120 seconds")

    def report(self):
        print(f"  max request {self.max_request:.3f}s, max individual service RSS {self.rss} KiB")
        print(f"  {self.samples} samples (KiB) local {self.local} including WAL {self.wal}, "
              f"evidence {self.evidence}, backup {self.backup}, min shared free {self.free // 1024}")


class Trustee:
    """Simulate fresh in-person confirmation. Persist the register apart from both roots."""

    def __init__(self, directory, key):
        self.path, self.initial = directory, key
        for i in range(3):  # publisher, auditor, intermittent reader
            with self.book(i, create=True):
                pass
        save(directory / "decisions", dict(initial=key.hex(), events=[]))

    def book(self, i, create=False):
        return PinBook(self.path / f"pins-{i}", self.initial, i, create=create)

    def current(self):
        data = load(self.path / "decisions")
        entries = tuple(Entry(e["number"], bytes.fromhex(e["old"]),
                              bytes.fromhex(e["new"]) if e["new"] else None, e["reason"],
                              bytes.fromhex(e["app"]), bytes.fromhex(e["context"]), e["revision"])
                        for e in data["events"])
        return Register(bytes.fromhex(data["initial"]), entries)

    def check(self, key):
        register = self.current()
        for i in range(3):
            with self.book(i) as book:
                pilot.require(book.current(register) == key)

    def refuse(self, offer):
        register = self.current()
        for i in range(3):
            with self.book(i) as book:
                pilot.require(book.confirm(offer, register) == "refused" and book.saved() == register)

    def record(self, entry):
        previous = self.current()
        register = Register(self.initial, previous.entries + (entry,))
        pilot.require(register.valid())
        data = load(self.path / "decisions")
        data["events"].append(dict(number=entry.number, old=entry.old.hex(), reason=entry.reason,
                                   new=entry.new.hex() if entry.new else None, revision=entry.revision,
                                   app=entry.app.hex(), context=entry.context.hex(), time_ns=time.time_ns()))
        save(self.path / "decisions", data)
        pilot.require(self.current() == register)
        for i in range(3):
            with self.book(i) as book:
                pilot.require(book.current(self.current()) is None)
                expected = "installed" if entry.new else "stopped"
                pilot.require(book.confirm(entry, self.current()) == expected)
        self.check(entry.new)


class Root(Drill):
    """W checks the exact request, signing events and SQL transition before release."""

    cluster_type = Primary
    application = None

    def setup_root(self, metrics):
        peer.PeerCase.setUp(self)
        self.enrol()
        self.metrics = metrics
        metrics.exports.extend([self.w, self.t])
        self.create()
        self.assertEqual(len(self.key), 265)
        self.assertEqual(load(self.w / "binding")["pin"], load(self.t / "register")["pin"])
        self.assertEqual(load(self.t / "register")["pin"]["public_key"], binary(self.key))

    def activate(self, trustee):
        self.trustee = trustee
        self.authorized()
        self.receipts = self.t / "exports"
        self.receipts.mkdir(mode=0o700)
        self.front = self.enterContext(socket.socket(socket.AF_UNIX))
        self.front.bind(str(self.t / "clients"))
        self.front.listen(1)
        self.front.settimeout(10)
        for i in (1, 2):
            self.issue_reader(i)
        readers = {i: api.Reader(i, bytes.fromhex(token), mode)
                   for i, token, _, mode in self.readers.values()}
        self.app = pilot.Batch(self.service(), readers,
                               lambda name, data: save(self.receipts / name, data), self.export)
        with self.calls(self.app.genesis):
            for i in (1, 2):
                self.checkpoint(i, 0, 0, 0)
        self.assertEqual(self.export("genesis")["commitment"], self.history.genesis.commitment.hex())

    def authorized(self):
        self.trustee.check(self.key)
        for path in (self.t / "register", self.w / "binding"):
            record = load(path)
            self.assertIs(record["retired"], False)
            self.assertTrue(record["pin"] == dict(public_key=binary(self.key), root_id=self.rid))
        self.assertEqual(load(self.w / "binding")["service"], self.service_id())

    def export(self, name):
        return load(self.receipts / name)

    def service(self):
        principal, generation, token = self.who
        v = api.Verifier(executable=REF, key=self.key, app=APP, context=CONTEXT)
        return api.Service(verifier=v, run_dir=self.t, principal=principal,
                           generation=generation, token=bytes.fromhex(token))

    @contextmanager
    def calls(self, function, *args, **kwargs):
        # The application runs unchanged against W's private Unix socket. The
        # test drives the independent expected sequence on the supervisor thread.
        with ThreadPoolExecutor(1) as pool:
            self.next_request = time.monotonic()
            self.previous = None
            self.application = pool.submit(function, *args, **kwargs)
            try:
                yield
                self.application.result(timeout=15)
                self.metrics.request(self.previous)
            except BaseException:
                self.front.close()
                raise
            finally:
                self.application = None

    def accept(self):
        try:
            self.connection, _ = self.front.accept()
        except TimeoutError:
            self.application.result(timeout=1)
            self.fail("missing v1 request")
        self.connection.settimeout(10)
        with self.connection.makefile("rb") as stream:
            self.request = stream.readline(1 << 20)
        # The next serialized call bounds the prior one through local verification
        # and export. At this point the client cannot be replacing a receipt.
        if self.previous is not None:
            self.metrics.request(self.previous)
        self.previous = self.next_request

    def client(self, owner, *words):
        if self.application is None:
            return super().client(owner, *words)  # supervisor refusal probes only
        self.assertTrue(self.request == (line(*owner, *words) + "\n").encode(), "unexpected v1 request")
        self.answer = super().client(owner, *words)
        return self.answer

    @contextmanager
    def dispatch(self, kind):
        start = time.monotonic()
        self.connection = None
        try:
            if self.application is not None:
                self.accept()
            self.metrics.sample(self.cluster)
            if kind != "create":
                self.authorized()
            with super().dispatch(kind):
                yield
            if self.connection:
                self.next_request = time.monotonic()
                if kind == "publish" and len(self.records) == 3 and not self.dropped:
                    self.dropped = True
                    print(f"  drop publication 2 after durable END {self.log.read().sequence}")
                else:
                    self.connection.sendall((self.answer + "\n").encode())
        finally:
            if self.connection:
                self.connection.close()
        self.metrics.request(start)

    def kill(self):
        self.metrics.signer(self.process.pid)
        super().kill()

    def oracle(self, i, *, create=False):
        return Reader(self.base / f"model-{i}", self.history, create=create, archive=True)

    def receive(self, number, k, verdict, flags="f"):
        bridge = self.entries[1].skip if number == 2 and k == 2 else None
        with self.oracle(number) as model:
            self.assertEqual(model.receive(self.records[k], bridge, require_full=flags == "f"), verdict)
        super().receive(number, k, verdict, flags)

    def checkpoint(self, number, version, count, prefix, gaps="-"):
        with self.oracle(number, create=count == 0) as model:
            cp = model.checkpoint()
            self.assertEqual(cp.head, self.entries[count - 1].after if count else self.history.genesis)
            self.assertEqual(cp.verified_prefix, prefix)
            self.assertEqual(cp.skipped, () if gaps == "-" else ((1, 2),))
            self.assertIsNone(cp.adopted_at)
            self.assertFalse(list(model.conflicts()))
            self.assertEqual(sum(model.retained(i) is not None for i in range(count)), version)
        super().checkpoint(number, version, count, prefix, gaps)

    def first(self):
        self.dropped = False
        with self.calls(self.app.first):
            self.plain(0)
            for k in range(3):
                self.publish(k)
                self.read(k)
                self.receive(1, k, "linked")
            self.receive(2, 0, "linked")
            self.checkpoint(2, 1, 1, 1)
            self.receive(2, 2, "incomplete")
            self.checkpoint(2, 1, 1, 1)
            self.receive(2, 2, "bridged", "-")
            self.checkpoints()
        self.assertTrue(self.dropped)
        self.assertFalse((self.receipts / "published-2").exists())
        self.assertEqual(self.mark(), (0, 16))
        self.assertEqual(len(self.seen), 5)
        print("  v1 uncertain, full bridge incomplete without advance, then bridged")
        self.charges([56463, 37738])

    def charges(self, expected):
        amounts = []
        for r in self.checked_rows()["reader"]:
            self.assertEqual(r["conflicts"], 0)
            amount = r["gaps"] * 96
            for row in self.rows["reader_record"]:
                if row["reader_id"] == r["reader_id"]:
                    amount += 160 + sum(len(bytes.fromhex(row[k][2:])) for k in ("document", "package"))
            self.assertLessEqual(amount, FLAGS[1])
            amounts.append(amount)
        self.assertEqual(amounts, expected)
        print(f"  archive charges {amounts} bytes, zero reader conflicts")

    def checked_rows(self):
        self.assertEqual(self.checked(), self.log.read().last)
        return self.rows

    def recover(self, facts):
        old = self.rotate(facts)
        with self.calls(pilot.refused, "refused", self.app.service.read, 0):
            self.unchanged("refused", "read", APP, 0, owner=old)
        self.app.service = self.service()
        with self.calls(self.app.heads, reopening=True):
            self.checkpoints()
        item = self.records[2]
        changed = document(2)
        self.assertNotEqual(self.history.digest(self.history.context(2, self.entries[2].before),
                                               changed), self.entries[2].skip[-64:])
        with self.calls(self.app.retry):
            self.read(2)
            self.unchanged(line("package", item.package), "publish", APP, 2, item.document)
            self.unchanged("conflict", "publish", APP, 2, changed)
        self.assertEqual(self.mark(), (1, 17))
        self.assertEqual(len(self.seen), 5)
        print("  previous owner refused, both checkpoints exact, retry identical, conflict, XMSS +0")

    def restart(self):
        start = time.monotonic()
        self.cluster.stop("immediate")
        self.kill()
        self.cluster.start()
        self.authorized()
        self.attempt("original primary after WAL replay", "RECOVER", "1111")
        with self.calls(self.app.plain, 4):
            self.plain(4)
        self.assertEqual(self.mark(), (1, 18))
        self.assertEqual(len(self.seen), 6)
        elapsed = time.monotonic() - start
        self.assertLess(elapsed, 900)
        print(f"  primary crash and signer kill through next verified signature {elapsed:.3f}s")

    def successor(self, start):
        with self.calls(self.app.successor, start):
            self.plain(0, document(start))
            self.publish(0, document(start + 1))
            self.read(0)
            for i in (1, 2):
                self.receive(i, 0, "linked")
                self.checkpoint(i, 1, 1, 1)
        self.assertEqual(len(self.seen), 3)
        self.charges([18821, 18821])
        print("  B fresh genesis, publication 0 at 0/1, both count and prefix 1")


class Scenario(Root):
    def setUp(self):
        print(f"\n{self.reason} A -> B")
        self.assertTrue(self.cluster.exclusive())
        self.assertFalse(processes("cylor_service"))
        self.assertEqual(self.cluster.sql("SHOW server_version_num"), "170012")
        start = time.monotonic()
        self.setup_root(Resources())
        self.activate(Trustee(self.t, self.key))
        self.first()
        elapsed = time.monotonic() - start
        self.assertLess(elapsed, 600)
        print(f"  first accelerated batch including enrolment {elapsed:.3f}s")
        self.backup_to(self.cluster.base / "backup")
        self.restart()

    def prepare(self, *, live):
        self.assertEqual(set(processes("cylor_service")), {self.process.pid} if live else set())
        b = Root()
        self.addCleanup(b.doCleanups)
        b.base = self.base / "B"
        b.base.mkdir(mode=0o711)
        b.cluster = copy(self.cluster)
        b.cluster.database = "successor"
        b.setup_root(self.metrics)
        self.assertNotEqual(b.key, self.key)
        self.assertNotEqual(b.service_id(), self.service_id())
        self.assertNotEqual(b.history.genesis, self.history.genesis)
        self.assertEqual(b.mark(), (0, 0))
        self.assertFalse(b.readers or b.seen)
        return b

    def interrupt_publication(self):
        start = time.monotonic()
        self.metrics.sample(self.cluster)
        self.authorized()
        save(self.receipts / "input-3", document(5).hex())
        # W observes an unmarked burn but cannot close BEGIN after killing the worker.
        self.hold("after-commit", "publish", APP, 3, document(5))
        rows = snapshot(self.cluster)
        self.assertEqual((rows["root"][0]["version"], rows["branch"][1]["next_position"]), (19, 6))
        self.assertTrue(rows["publication"] == self.rows["publication"])
        self.assertEqual(self.mark(), (1, 18))
        self.interrupt()
        self.metrics.request(start)
        decision, facts, why = self.decide()
        self.assertEqual((decision, facts), ("RETIRE", FACTS[:-1]))
        self.assertEqual(self.log.read().pending, "publish")
        self.check_reply(self.client(self.who, "read", APP, 0), "stopped")
        self.trace()
        self.assertEqual(len(self.seen), 6)
        print(f"  burn 0/5, no append, {why}, withheld latest, read stopped, no recovery or XMSS")

    def run_change(self):
        veto = Entry(1, self.key, None, self.reason)
        emergency = self.reason == "retired"
        if emergency:
            start = time.monotonic()
            self.interrupt_publication()
        else:
            self.assertEqual(schedule(self.history.capacity - 5, 3), "prepare")
            b = self.prepare(live=True)
            self.trustee.refuse(replace(veto, new=b.key))
            self.trustee.check(self.key)
            self.checked_rows()
            self.check_exports()
            print("  three days left simulated, B preview refused, A still selected")
            start = time.monotonic()
        self.trustee.record(veto)
        self.retire()
        self.front.close()
        self.trustee.check(None)
        self.assertIsNotNone(self.process.poll())
        if emergency:
            b = self.prepare(live=False)
        cut = replace(veto, new=b.key)
        self.trustee.refuse(cut)
        self.trustee.check(None)
        self.assertEqual(b.mark(), (0, 0))
        self.trustee.record(cut)
        self.trustee.refuse(replace(cut, new=self.key))
        print("  veto durable, unauthorized B refused, full B confirmed by publisher and readers")
        b.activate(self.trustee)
        b.successor(6 if emergency else 5)
        elapsed = time.monotonic() - start
        self.assertLess(elapsed, 86400)
        print(f"  interruption or planned veto through verified B and checkpoints {elapsed:.3f}s")
        self.trustee.record(Entry(2, b.key, None, "retired"))
        b.retire()
        b.front.close()
        self.assertFalse(processes("cylor_service"))
        self.audit(b)
        self.metrics.sample(self.cluster)
        self.metrics.report()

    def audit(self, b):
        self.trustee.check(None)
        self.check_exports()
        register = self.trustee.current()
        self.assertEqual(register.entries[1].new, b.key)
        first = pilot.record(self.export("row-0"))
        other = pilot.record(b.export("row-0"))
        # Equal indexes need no intervening skips. A missing bridge cannot
        # explain inconclusive here. Authenticate each export under its own pin.
        for root, own in ((self, first), (b, other)):
            v = api.Verifier(executable=REF, key=root.key, app=APP, context=CONTEXT)
            self.assertEqual(root.history.inspect(own), root.entries[0])
            self.assertEqual(v.inspect(own).index, 0)
            self.assertEqual(v.compare(own, own), "agree")
            pilot.refused("inconclusive", v.compare, first, other)
            self.assertEqual(root.history.compare(first, other), "inconclusive")
        print("  signers offline, A notes and packages verified, prefixes 3/1 gap [1,2) intact")
        print("  authenticated both records 0, cross-root comparisons inconclusive under both pins")

    def check_exports(self):
        v = api.Verifier(executable=REF, key=self.trustee.current().initial, app=APP, context=CONTEXT)
        pilot.audit(v, self.export)
        self.assertEqual(self.export("genesis"), pilot.summary(api.Checkpoint(
            0, 0, self.history.genesis.commitment, 0, 0, None, (), 0, 0)))
        last = pilot.record(self.export("row-2"))
        for k, item in enumerate(self.records):
            row = self.export(f"row-{k}")
            saved = pilot.record(row)
            self.assertTrue((item.document, item.package) == (saved.document, saved.package))
            entry = self.history.inspect(saved)
            self.assertEqual(row["skip"], entry.skip.hex())
            self.assertEqual(v.inspect(saved), api.Endpoint(k, entry.before, entry.after.commitment,
                                                          entry.after.ordinal))
        for i in (1, 2):
            with self.oracle(i) as reader:
                cp = reader.checkpoint()
                kept = [k for k in range(3) if reader.retained(k)]
                self.assertEqual(kept, [0, 1, 2] if i == 1 else [0, 2])
                self.assertEqual(cp.skipped, () if i == 1 else ((1, 2),))
                self.assertEqual(self.export(f"head-{i}"), pilot.summary(api.Checkpoint(
                    len(kept), 3, cp.head.commitment, 4, cp.verified_prefix, None, cp.skipped,
                    len(kept), 0)))
        self.assertFalse((self.receipts / "reader-2-1").exists())
        bridge = bytes.fromhex(self.export("reader-2-2")["bridge"])
        self.assertEqual(self.history.compare(pilot.record(self.export("row-0")), last, bridge),
                         "agree")


class Scheduled(Scenario):
    reason = "scheduled"
    test_scheduled = Scenario.run_change


class Emergency(Scenario):
    reason = "retired"
    test_emergency = Scenario.run_change


if __name__ == "__main__":
    print(f"revision {sys.argv.pop(1)} Python {sys.version.split()[0]}, serial 0x11, {FLAGS}")
    pilot.require(sys.version_info[:3] == (3, 13, 5))
    print(f"cylorRef SHA3-512 {digest(REF.read_bytes())}")
    quota, period = map(int, (CG / "cpu.max").read_text().split())
    pilot.require(quota == 4 * period and int((CG / "memory.max").read_text()) == 4 * GIB)
    pilot.require(int((CG / "memory.swap.max").read_text()) == 0)
    result = unittest.main(exit=False, verbosity=2).result
    print("combined cgroup CPU", (CG / "cpu.stat").read_text().splitlines()[0],
          "memory.peak bytes", (CG / "memory.peak").read_text().strip())
    print("memory.pressure", (CG / "memory.pressure").read_text().strip())
    sys.exit(not (result.wasSuccessful() and result.testsRun == 2))
