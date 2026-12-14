"""Recover the signing service against a private PostgreSQL 17 primary.

    make -C security postgres-recovery

One disposable root per test. The service's stdout orders the transaction
and hash boundaries. The client checks replies, and a separate connection
checks the durable rows. Never print credentials, seed material or records.
"""
from hashlib import sha3_512
import select
import shutil
import socket
import subprocess

from history import HEADER, History, Record, index
from test_postgres import APP, BIN, DOC, FACTS, PostgresCase, ask, line, reply, send

PLAIN = ("plain", b"\x01", b"\x02")


def publish(k):
    return ("publish", APP, k, DOC + bytes([k]))


def signing(address):
    return f"commit reserved enter xmss({address}) returned"


class SigningTrace:
    def check_reply(self, actual, expected):
        """Compare every byte without echoing tokens or packages on failure."""
        kind = expected.partition(" ")[0] or "no"
        self.assertTrue(actual == expected, f"expected {kind} reply")

    def trace(self, expected="", pause=None):
        """Drain *all* events to a synchronous delimiter, even on denials."""
        if pause is None:
            self.check_reply(self.control("trace"), "tracing")
        end = f"paused {pause}" if pause else "trace"
        events = []
        while (event := self.printed()) != end:
            if event.startswith("xmss "):
                _, tree, leaf = event.split()
                self.assertIn(tree, self.trees)
                self.assertNotIn((tree, leaf), self.seen, "physical leaf signed twice")
                self.seen.add((tree, leaf))
                event = f"xmss({self.trees[tree]}{leaf})"
            events.append(event)
        actual = " ".join(events).replace("before-commit after-commit", "commit")
        if actual or pause:
            print("  " + actual + (f" [held {pause}]" if pause else ""))
        self.assertEqual(actual, expected)

    def mark(self):
        image = (self.dir / "mark/current").read_bytes()
        self.assertEqual(image[:64], sha3_512(image[64:]).digest())
        return int.from_bytes(image[-128:-64], "big"), int.from_bytes(image[-64:], "big")


class Recovery(SigningTrace, PostgresCase):
    def create(self, profile=0):
        key, root, owner = self.spawn("checkService", "create", profile, 1)
        self.key = bytes.fromhex(key.removeprefix("key "))
        self.history = History(self.key, APP)
        self.root = self.history.root.hex()
        self.assertEqual(root, "root " + self.root)
        self.who = self.owner(owner)
        self.seen = set()
        # Profiles 0x00 and 0x10 have one XMSS tree per slot. The first
        # 68 bytes of a descriptor are the chain end and the XMSS OID.
        descriptor = self.key[69:]
        self.trees = {descriptor[68:132].hex(): ""}
        self.records = []
        self.entries = []
        self.trace()
        print(f"\n{self._testMethodName} profile={profile:#04x}")

    def queue(self, request, control=False):
        s = socket.socket(socket.AF_UNIX)
        self.addCleanup(s.close)
        s.settimeout(120)
        s.connect(str(self.run_dir / ("control" if control else "clients")))
        words = request if control else (*self.who, *request)
        s.sendall((line(*words) + "\n").encode())
        return s

    def hold(self, request, event, expected, nth=1, control=False):
        self.check_reply(self.control("hold", event, nth), "armed")
        self.waiting = self.queue(request, control)
        self.trace(expected, event)

    def resume(self, action=b"go\n"):
        self.process.stdin.write(action)
        self.process.stdin.flush()
        return reply(self.waiting)

    def interrupt(self):
        self.kill()
        self.check_reply(reply(self.waiting), "")
        print("  SIGKILL -> no reply")

    def restart(self):
        key, root, status = self.spawn("checkService", "serve")
        self.assertEqual(key, line("key", self.key))
        self.assertEqual(root, "root " + self.root)
        self.trace()
        return status.split()[0]

    def version(self):
        return tuple(map(int, self.root_sql("generation, version").split("|")))

    def check_rotation(self, new):
        # Test revocation independently of the generation check. Keep
        # both tokens out of assertion messages.
        self.assertTrue(new[2] != self.who[2], "owner token reused")
        self.check_reply(self.client((*new[:2], self.who[2]), *PLAIN), "refused")

    def recover(self):
        generation, version = self.version()
        self.check_reply(self.client(self.who, *PLAIN), "stopped")
        new = self.owner(self.control("recover", *FACTS))
        self.assertEqual(new[:2], (1, generation + 1))
        self.check_reply(self.client(self.who, *PLAIN), "refused")
        self.check_rotation(new)
        self.assertEqual(self.version(), (generation + 1, version + 1))
        self.assertEqual(self.mark(), self.version())
        self.who = new
        self.trace("commit")
        self.archive()
        print(f"  recovered generation={new[1]} head={len(self.records)} old owner refused")

    def branch_is(self, *positions):
        rows = self.root_sql("level, next_position", "branch", " ORDER BY level")
        self.assertEqual(rows.splitlines(), [f"{i}|{n}" for i, n in enumerate(positions)])
        print("  next", *positions)

    def archive(self):
        """Exact rows by (app, k), including the previous head, or no rows."""
        app = self.root_sql("encode(app,'hex'), count, encode(head,'hex')", "application")
        if not self.records:
            self.assertEqual(app, "")
            return
        head = self.entries[-1].after.commitment.hex()
        self.assertEqual(app, f"{APP.hex()}|{len(self.records)}|{head}")
        rows = self.cluster.sql(
            "SELECT encode(k,'hex'), encode(p.before,'hex'), encode(p.commitment,'hex'), "
            "encode(p.package,'hex'), encode(p.skip,'hex') FROM cylor.publication p "
            f"JOIN cylor.application USING (app_id) WHERE root_id = '\\x{self.root}' ORDER BY k")
        self.assertEqual(len(rows.splitlines()), len(self.records))
        for row, record, entry in zip(rows.splitlines(), self.records, self.entries):
            expected = [index(entry.k), entry.before, entry.after.commitment,
                        record.package, entry.skip]
            self.assertTrue(list(map(bytes.fromhex, row.split("|"))) == expected,
                            f"stored row {entry.k} differs")

    def committed(self, k, ordinal, delivered=None, document=None):
        """Authenticate the actual SQL package independently, even when lost."""
        self.assertEqual(k, len(self.records))
        raw = self.cluster.sql(
            "SELECT encode(package,'hex') FROM cylor.publication JOIN cylor.application "
            f"USING (app_id) WHERE root_id = '\\x{self.root}' AND k = '\\x{index(k).hex()}'")
        record = Record(publish(k)[-1] if document is None else document, bytes.fromhex(raw))
        entry = self.history.inspect(record)
        prev = self.entries[-1].after if k else self.history.genesis
        self.assertEqual((entry.k, entry.before, entry.after.ordinal), (k, prev.commitment, ordinal))
        self.assertGreater(ordinal, prev.ordinal)
        self.records.append(record)
        self.entries.append(entry)
        self.archive()
        if delivered is not None:
            self.check_reply(delivered, line("package", record.package))
        outcome = "delivered" if delivered is not None else "no delivery"
        print(f"  stored k={k} ordinal={ordinal} {outcome}")

    def retry(self, k):
        before = self.version()
        self.check_reply(self.client(self.who, *publish(k)), line("package", self.records[k].package))
        self.check_reply(self.client(self.who, "read", APP, k),
                         line("row", self.records[k].package, self.entries[k].skip))
        self.check_reply(self.client(self.who, "publish", APP, k, b"other"), "conflict")
        self.trace()
        self.assertEqual(self.version(), before)
        self.archive()
        print(f"  retry k={k} exact package and skip, conflict refused, no write or XMSS")

    def test_activation(self):
        self.create(0x10)
        # Kill inside the transaction installing the first child.
        self.hold(publish(0), "before-commit", signing(0) + " before-commit", 2)
        self.branch_is(1)
        self.interrupt()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.branch_is(1)

        # The second child survives even a kill before its first burn.
        self.hold(publish(0), "activated", signing(1) + " commit activated")
        self.branch_is(2, 0)
        cert = bytes.fromhex(self.root_sql("encode(certificate,'hex')", "branch", " AND level=1"))
        self.assertEqual(int.from_bytes(cert[:4], "big"), 1)
        descriptor = cert[68:]
        self.trees[descriptor[68:132].hex()] = "1/"
        self.interrupt()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        delivered = self.client(self.who, *publish(0))
        self.trace(signing("1/0") + " commit deliver")
        self.committed(0, self.history.width, delivered)
        signature = self.records[0].package[HEADER:]
        self.assertTrue(signature[1:1 + len(cert)] == cert, "active certificate changed")
        self.branch_is(2, 1)
        self.retry(0)

    def test_publication(self):
        self.create()
        # Drop the reservation acknowledgement. The database got the
        # transaction even though the service did not advance its mark.
        before = self.mark()
        self.hold(publish(0), "after-commit", "commit")
        self.check_reply(self.resume(b"lose\n"), "halted")
        self.assertEqual(self.mark(), before)
        print("  reservation answer dropped -> halted")
        self.branch_is(1)
        self.recover()

        # Crash PostgreSQL with a signed but uncommitted publication.
        self.hold(publish(0), "before-commit", signing(1) + " before-commit", 2)
        self.cluster.stop("immediate")
        try:
            self.check_reply(self.resume(), "halted")
            self.check_reply(self.control("recover", *FACTS), "stopped")
        finally:
            self.cluster.start()
        print("  primary crash before append commit -> halted, WAL recovery")
        self.branch_is(2)
        self.recover()

        # Drop the append acknowledgement. Compare with what was stored
        # before the next owner asks for the package.
        self.hold(publish(0), "after-commit", signing(2) + " commit", 2)
        self.check_reply(self.resume(b"lose\n"), "halted")
        print("  append answer dropped -> halted")
        self.committed(0, 2)
        self.recover()
        self.retry(0)

        self.hold(publish(1), "deliver", signing(3) + " commit deliver")
        self.committed(1, 3)
        self.interrupt()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.retry(1)

        # Two connected clients submit the same index while the first
        # request is held. Neither has received a reply yet.
        self.hold(publish(2), "enter", "commit reserved enter")
        duplicate = self.queue(publish(2))
        conflict = self.queue(("publish", APP, 2, b"other"))
        delivered = self.resume()
        self.assertTrue(reply(duplicate) == delivered, "duplicate reply differs")
        self.check_reply(reply(conflict), "conflict")
        self.trace("xmss(4) returned commit deliver")
        print("  queued duplicate exact, competing document refused")
        self.committed(2, 4, delivered)
        self.branch_is(5)
        self.retry(0)

    def replace_owner(self):
        """Inject a generation change while the service connection is healthy."""
        self.assertEqual(self.cluster.sql(
            "UPDATE cylor.root SET generation=generation+1, version=version+1, "
            f"credential=sha512(credential) WHERE root_id='\\x{self.root}'"), "UPDATE 1")

    def test_ownership(self):
        self.create()
        # Between the durable reservation and the final ownership read.
        self.hold(PLAIN, "reserved", "commit reserved")
        self.replace_owner()
        self.check_reply(self.resume(), "halted")
        self.trace()
        self.branch_is(1)
        print("  injected generation change -> halted before XMSS")
        self.recover()

        # Now hold *after* that read. The supervisor must exclude the
        # live process, even if PostgreSQL loses its advisory lock.
        self.hold(PLAIN, "enter", "commit reserved enter")
        other = self.base / "other"
        other.mkdir()
        command = [BIN / "checkService", *self.service_flags, "serve"]
        second = subprocess.run([*command, self.dir, other, self.signer],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(second.returncode, 0)
        self.assertIn("cannot lock store", second.stderr)
        clone = shutil.copytree(self.dir, self.base / "copy")
        p = subprocess.Popen([*command, clone, other, self.signer],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
        self.addCleanup(self.reap, p)
        # Read the clone's output independently from the held worker.
        for name in (b"key ", b"root ", b"stopped", b"listening"):
            self.assertTrue(select.select([p.stdout], [], [], 120)[0], "clone did not start")
            self.assertTrue(p.stdout.readline().startswith(name))
        control = other / "control"
        self.check_reply(ask(control, "trace"), "tracing")
        # Even a false assertion of exclusion cannot take the held lock.
        self.check_reply(ask(control, "recover", *FACTS), "stopped")
        self.assertTrue("another session" in ask(control, "status"), "session lock not reported")
        self.cluster.stop("immediate")
        self.cluster.start()
        self.check_reply(ask(control, "recover", *FACTS[1:]), "stopped")
        self.check_reply(ask(other / "clients", *self.who, *PLAIN), "stopped")
        self.check_reply(ask(control, "trace"), "tracing")
        p.kill()
        stdout, _ = p.communicate(timeout=10)
        self.assertEqual(stdout, b"trace\ntrace\n")
        shutil.rmtree(clone)
        print("  duplicate locked out, clone stopped, signer-fenced withheld after primary crash")
        self.interrupt()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.branch_is(2)
        self.signature(self.key, self.who, 2)
        self.trace(signing(2))
        self.branch_is(3)

        # A real handoff commits while a client still has the old token.
        # Queue that client's request before the supervisor gets its reply.
        self.hold(("handoff", *self.who[:2], 2), "after-commit", "commit", control=True)
        stale = self.queue(PLAIN)
        new = self.owner(self.resume())
        self.assertEqual(new[:2], (2, 4))
        self.check_reply(reply(stale), "refused")
        self.check_rotation(new)
        self.trace()
        self.signature(self.key, new, 3)
        self.trace(signing(3))
        print("  handoff to owner 2 generation 4, queued old owner refused")

    def provision(self):
        token = self.control("reader", 5, APP, "archive")
        self.assertTrue(token.startswith("reader "))
        self.reader = (5, token.split()[1], APP, "archive")
        self.trace("commit")

    def append(self, k, document=None):
        request = publish(k) if document is None else ("publish", APP, k, document)
        result = self.client(self.who, *request)
        self.trace(signing(k) + " commit deliver")
        self.committed(k, k, result, document)

    def receive(self, k, bridge="-"):
        record = self.records[k]
        return ("receive", *self.reader, record.document, record.package, bridge, "-")

    def checkpoint(self, count, version, prefix, gaps):
        head = self.entries[count - 1].after
        expected = line("checkpoint", version, count, head.commitment, head.ordinal + 1,
                        prefix, "-", gaps, version, 0)
        self.check_reply(self.client(self.who, "checkpoint", *self.reader), expected)
        self.trace()
        print(f"  reader count={count} version={version} prefix={prefix} gaps={gaps}")
        return expected

    def first_record(self):
        self.create()
        self.provision()
        self.append(0)
        self.check_reply(self.client(self.who, *self.receive(0)), "linked")
        self.trace("commit")
        return self.checkpoint(1, 1, 1, "-")

    def test_archive_load(self):
        self.interrupted_archive(17)

    def test_large_archive_load(self):
        # Two records fit in the row limit. Their byte charges must force
        # two separate fetches or the second pause will never be reached.
        self.interrupted_archive(2, 1 << 20)

    def retained(self, n):
        rows = self.root_sql("encode(document,'hex'), encode(package,'hex')",
                             "reader_record", " AND reader_id = 5 ORDER BY seq")
        self.assertTrue(rows.splitlines() == [
            f"{r.document.hex()}|{r.package.hex()}" for r in self.records[:n]])

    def test_large_archive_write(self):
        self.create()
        self.provision()
        self.append(0, b"")
        self.check_reply(self.client(self.who, *self.receive(0)), "linked")
        self.trace("commit")
        old = self.checkpoint(1, 1, 1, "-")
        self.append(1, bytes(range(256)) * 4096)

        # The SQL write and readback have finished, but COMMIT hasn't run.
        before = self.version()
        self.hold(self.receive(1), "before-commit", "before-commit")
        self.interrupt()
        self.assertEqual(self.version(), before)
        self.retained(1)
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.assertEqual(self.checkpoint(1, 1, 1, "-"), old)

        # Lose the answer to the same receive after COMMIT and replay WAL.
        self.hold(self.receive(1), "after-commit", "commit")
        self.interrupt()
        self.cluster.stop("immediate")
        self.cluster.start()
        self.retained(2)
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.checkpoint(2, 2, 2, "-")
        self.check_reply(self.client(self.who, *self.receive(1)), "stale")
        self.trace()
        self.retained(2)
        self.signature(self.key, self.who, 2)
        self.trace(signing(2))

    def interrupted_archive(self, n, size=None):
        self.create()
        self.provision()
        for k in range(n):
            self.append(k, bytes([k]) * size if size else None)
            self.check_reply(self.client(self.who, *self.receive(k)), "linked")
            self.trace("commit")
        expected = self.checkpoint(n, n, n, "-")

        self.retained(n)
        self.kill()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        before = self.version()
        self.hold(("checkpoint", *self.reader), "archive-batch",
                  "archive-batch archive-batch", nth=2)
        self.interrupt()
        self.assertEqual(self.version(), before)
        self.retained(n)
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.assertEqual(self.checkpoint(n, n, n, "-"), expected)
        self.check_reply(self.client(self.who, *self.receive(0)), "stale")
        self.retained(n)
        self.signature(self.key, self.who, n)
        self.trace(signing(n))

    def test_client(self):
        # A client keeps its old checkpoint and a pending publish(1)
        # request, including the token. Restore that copy twice.
        old = self.first_record()
        snapshot = self.base / "client"
        snapshot.write_bytes((line(*self.who, *publish(1)) + "\n").encode())
        self.append(1)
        self.append(2)
        bridge = self.entries[1].skip
        self.check_reply(self.client(self.who, *self.receive(2, bridge)), "bridged")
        self.trace("commit")
        before = self.version()
        answer = send(self.run_dir / "clients", snapshot.read_bytes())
        self.check_reply(answer, line("package", self.records[1].package))
        self.check_reply(self.client(self.who, *self.receive(0)), "stale")
        current = self.checkpoint(3, 2, 1, "1:2")
        self.assertNotEqual(old, current)
        self.assertEqual(self.version(), before)
        print("  old client -> stored package, old record stale, checkpoint advanced")

        self.append(3)
        # Kill after the reader commit but before acknowledgement. Replay
        # WAL as well, so the service must rebuild the gapped checkpoint.
        self.hold(self.receive(3), "after-commit", "commit")
        self.interrupt()
        self.cluster.stop("immediate")
        self.cluster.start()
        self.assertEqual(self.restart(), "stopped")
        self.recover()
        self.check_reply(send(self.run_dir / "clients", snapshot.read_bytes()), "refused")
        self.check_reply(self.client(self.who, *self.receive(3)), "stale")
        self.checkpoint(4, 3, 1, "1:2")
        self.retry(1)
        self.branch_is(4)

    def backup(self):
        self.backup_dir = self.run_dir / "backup"
        self.cluster.run("pg_basebackup", "-h", self.base, "-U", "postgres",
                         "-D", self.backup_dir, "-c", "fast", "-X", "stream")
        self.saved_version = self.version()
        self.assertEqual(self.mark(), self.saved_version)
        print(f"  online backup generation,version={self.saved_version}")

    def restore(self):
        self.cluster.stop()
        # Only this test's private cluster. No surviving primary or WAL
        # from which the supervisor could establish the lost boundary.
        shutil.rmtree(self.cluster.data)
        self.backup_dir.rename(self.cluster.data)
        self.cluster.start()
        self.assertEqual(self.restart(), "stopped")
        self.assertEqual(self.version(), self.saved_version)
        print(f"  restored generation,version={self.version()} mark={self.mark()}")

    def retire(self):
        before = self.version()
        self.check_reply(self.control("recover", *FACTS[:-1]), "stopped")
        self.assertTrue("four facts" in self.control("status"), "missing recovery fact not reported")
        requests = [PLAIN, publish(0), ("read", APP, 0)]
        if self.records:
            requests.extend([("checkpoint", *self.reader), self.receive(0)])
        for request in requests:
            self.check_reply(self.client(self.who, *request), "stopped")
        self.check_reply(self.control("handoff", *self.who[:2], 2), "refused")
        self.assertEqual(self.version(), before)
        self.trace()
        self.check_reply(self.control("retire"), "retired")
        self.assertEqual(self.root_sql("retired"), "t")
        self.check_reply(self.client(self.who, *PLAIN), "retired")
        self.trace("commit")
        self.kill()
        self.assertEqual(self.restart(), "retired")
        self.check_reply(self.control("recover", *FACTS), "retired")
        for request in requests:
            self.check_reply(self.client(self.who, *request), "retired")
        self.trace()
        print("  latest withheld -> stopped, retired, restarted retired, no XMSS")

    def test_behind(self):
        self.first_record()
        self.backup()
        self.append(1)
        self.check_reply(self.client(self.who, *self.receive(1)), "linked")
        self.trace("commit")
        self.checkpoint(2, 2, 2, "-")
        self.kill()
        self.restore()
        self.branch_is(1)
        for table in ("application", "reader"):
            self.assertEqual(self.root_sql("count", table), "1")
        self.assertGreater(self.mark()[1], self.version()[1])
        # Deliberately overstate freshness to exercise the independent
        # signer-directory check. Even then no older head is served.
        self.check_reply(self.control("recover", *FACTS), "stopped")
        self.assertTrue("behind" in self.control("status"), "rollback not reported")
        print("  database behind mark -> stopped with publisher and reader at 1")
        self.retire()

    def test_unknown(self):
        self.create()
        self.backup()
        self.hold(PLAIN, "after-commit", "commit")
        self.branch_is(1)
        self.assertGreater(self.version()[1], self.mark()[1])
        self.interrupt()
        self.restore()
        self.branch_is(0)
        self.assertEqual(self.mark(), self.version())
        # Only the test observer saw the missing burn. A matching mark
        # alone cannot establish 'latest'. Do not authorize recovery.
        self.retire()
