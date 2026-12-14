"""One supervised batch per fresh peer-authenticated primary. Container only.

    make -C security postgres-witness

W and T are private sibling directories of the disposable installation. The
trace observer and the expected SQL rows are test oracles, never evidence for
a recovery decision. Only the supervisor may dispatch or release a reply.
"""
from contextlib import contextmanager
import os
from pathlib import Path
import pwd
import subprocess
import sys
import time
import unittest
from unittest.mock import patch

import cylor
from history import HEADER, History, Record, index
import postgres_accounts as peer
from postgres_witness import Journal, TABLES, boundary, digest, load, save, snapshot
from test_postgres import BIN, FACTS, SCHEMA, line
from test_postgres_recovery import SigningTrace, signing

APP = b"pilot"
FLAGS = ("--archive-bytes", 33554432)
PROFILE = 0x11
SERVICE = BIN / "checkService"


def document(number):
    return number.to_bytes(32, "big")


def binary(value):
    return "\\x" + value.hex()


def credential(token):
    return "\\x" + digest(bytes.fromhex(token))


def processes(user):
    """Live PIDs and their parents in this test's private PID namespace."""
    uid = pwd.getpwnam(user).pw_uid
    found = {}
    for status in Path("/proc").glob("[0-9]*/status"):
        try:
            fields = dict(row.split(":", 1) for row in status.read_text().splitlines())
        except (FileNotFoundError, ProcessLookupError):
            continue
        if int(fields["Uid"].split()[0]) == uid and fields["State"].split()[0] != "Z":
            found[int(fields["Pid"])] = int(fields["PPid"])
    return found


class DrillPrimary(peer.PeerCluster):
    replication = "local replication postgres peer\n"

    def start(self):
        super().start()
        self.launched = int((self.data / "postmaster.pid").read_text().splitlines()[0])

    def exclusive(self):
        live = processes("postgres")
        servers = {pid for pid, parent in live.items() if parent not in live}
        pid = int((self.data / "postmaster.pid").read_text().splitlines()[0])
        status = self.sql("""
            SELECT pg_is_in_recovery(), current_setting('data_directory'),
                current_setting('unix_socket_directories'), current_setting('listen_addresses'),
                (SELECT count(*) FROM pg_stat_activity WHERE backend_type='client backend'
                    AND pid <> pg_backend_pid()), (SELECT count(*) FROM pg_prepared_xacts)
        """)
        return (servers == {pid} and pid == self.launched and
                status == f"f|{self.data}|{self.base}||0|0")

    def installation(self, directory, run):
        system = self.sql("""
            SELECT system_identifier, timeline_id, current_database(), version(),
                current_setting('fsync'), current_setting('full_page_writes'),
                current_setting('synchronous_commit')
            FROM pg_control_system(), pg_control_checkpoint()
        """)
        roles = self.sql("""
            SELECT rolname, rolcanlogin, rolsuper, rolreplication FROM pg_roles
            WHERE rolname IN ('postgres','cylor_owner','cylor_signer') ORDER BY rolname
        """)
        schema = self.run("pg_dump", "--schema-only", self.conninfo("postgres"))
        # Recent pg_dump inserts a fresh random psql guard in each dump.
        stable = "\n".join(s for s in schema.splitlines() if not s.startswith(
            ("\\restrict ", "\\unrestrict ")))
        files = [SERVICE, self.bin / "postgres", SCHEMA, self.data / "pg_hba.conf",
                 self.data / "pg_ident.conf"]
        return dict(boot=Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
                    host=os.uname().nodename, system=system, roles=roles, schema=digest(stable.encode()),
                    files={str(p): digest(p.read_bytes()) for p in files},
                    signer=str(directory), sockets=str(run), database=self.conninfo("cylor_signer"),
                    flags=list(FLAGS), profile=PROFILE, app=APP.hex(), revision=2)

    def storage(self):
        info = self.data.stat()
        return [str(self.data), info.st_dev, info.st_ino]


class Drill(SigningTrace, peer.PeerCase):
    cluster_type = DrillPrimary

    def setUp(self):
        super().setUp()
        self.assertTrue(self.cluster.exclusive())
        self.assertFalse(processes("cylor_service"))
        self.enrol()
        start = time.monotonic()
        self.batch()
        self.assertLess(time.monotonic() - start, 600)

    def enrol(self):
        self.w = self.base / "W"
        self.t = self.base / "T"
        for directory in self.w, self.t:
            directory.mkdir(mode=0o700)
        self.log = Journal(self.w)
        installation = self.cluster.installation(self.dir, self.run_dir)
        self.assertTrue(installation["system"].endswith("|on|on|on"))
        tables = self.cluster.sql("SELECT relname FROM pg_class WHERE relnamespace = "
                                  "'cylor'::regnamespace AND relkind IN ('r','p') ORDER BY oid")
        self.assertEqual(tables.splitlines(), list(TABLES))
        self.log.enrol(dict(installation=installation, storage=self.cluster.storage()))
        for program in SERVICE, self.cluster.bin / "postgres":
            print(f"  {program.name} SHA3-512 {installation['files'][str(program)]}")
        self.rows = {table: [] for table in TABLES}
        self.rows["meta"] = [dict(only_row=True, schema_version=1)]
        self.records, self.entries, self.readers, self.seen = [], [], {}, set()

    def checked(self):
        """Check every column against the independently expected transition."""
        rows = snapshot(self.cluster)
        for table in TABLES:
            self.assertTrue(rows[table] == self.rows[table], f"unexpected {table} rows")
        return boundary(rows, self.mark()) if rows["root"] else None

    @contextmanager
    def dispatch(self, kind):
        start = time.monotonic()
        finish = self.log.begin(kind, self.checked())
        yield  # private reply, validate it and update expected rows, or leave BEGIN open
        finish(self.checked())
        self.assertLess(time.monotonic() - start, 120)

    def service_id(self):
        # Only the public service identifier at the end of the image.
        with (self.dir / "current").open("rb") as image:
            image.seek(-64, os.SEEK_END)
            return binary(image.read(64))

    def create(self):
        with self.dispatch("create"):
            key, root, first = self.spawn("checkService", "create", PROFILE, 1, *FLAGS)
            self.key = bytes.fromhex(key.removeprefix("key "))
            self.history = History(self.key, APP)
            self.rid = binary(self.history.root)
            self.assertEqual(root, line("root", self.history.root))
            self.assertEqual(self.key[4], PROFILE)
            self.who = self.owner(first)
            self.assertEqual(self.who[:2], (1, 0))
            self.trees = {self.key[69 + 68:69 + 132].hex(): ""}
            self.trace()
            service = self.service_id()
            pin = dict(public_key=binary(self.key), root_id=self.rid)
            save(self.t / "register", dict(pin=pin, retired=False))
            save(self.w / "binding", dict(pin=pin, service=service, retired=False))
            self.root_row = dict(**pin, profile=PROFILE, revision=2, service=service, principal=1,
                                 generation=0, credential=credential(self.who[2]), version=0,
                                 retired=False)
            self.rows["root"].append(self.root_row)
            self.rows["branch"].append(dict(root_id=self.rid, level=0, next_position=0,
                                            certificate=None))

    def provision(self, number):
        self.issue_reader(number)
        self.checkpoint(number, 0, 0, 0)

    def issue_reader(self, number):
        with self.dispatch("reader"):
            answer = self.control("reader", number, APP, "archive")
            self.assertTrue(answer.startswith("reader "))
            token = answer.split()[1]
            self.readers[number] = (number, token, APP, "archive")
            self.trace("commit")
            self.rows["reader"].append(dict(root_id=self.rid, reader_id=number, app=binary(APP),
                revision=2, archive=True, credential=credential(token), version=0, count=0,
                commitment=binary(self.history.genesis.commitment), last_ordinal=None,
                adopted=None, records=0, gaps=0, conflicts=0))
            self.root_row["version"] += 1

    def spent(self, signature, ordinal, publication=False):
        _, _, descriptor, xmss = cylor.sizes(PROFILE)
        certificate = signature[1:1 + 68 + descriptor + xmss]
        events = ""
        if ordinal == 0:
            self.certificate = certificate
            self.trees[certificate[68 + 68:68 + 132].hex()] = "0/"
            self.rows["branch"][0]["next_position"] = 1
            self.rows["branch"].append(dict(root_id=self.rid, level=1, next_position=0,
                                             certificate=binary(certificate)))
            self.root_row["version"] += 2
            events = signing(0) + " commit activated "
        self.assertTrue(certificate == self.certificate, "installed certificate changed")
        self.assertEqual(self.rows["branch"][1]["next_position"], ordinal)
        self.rows["branch"][1]["next_position"] += 1
        self.root_row["version"] += 1
        self.trace(events + signing(f"0/{ordinal}") + (" commit deliver" if publication else ""))

    def plain(self, ordinal, doc=None):
        if doc is None:
            doc = document(ordinal)
        with self.dispatch("plain"):
            answer = self.client(self.who, "plain", b"batch", doc)
            self.assertTrue(answer.startswith("signature "))
            signature = bytes.fromhex(answer[10:])
            self.assertEqual(cylor.verify(self.key, b"batch", doc, signature), (0, ordinal))
            self.spent(signature, ordinal)
        print(f"  offline plain 0/{ordinal} verified")

    def publish(self, k, doc=None):
        if doc is None:
            doc = document(k + 1)
        with self.dispatch("publish"):
            answer = self.client(self.who, "publish", APP, k, doc)
            self.assertTrue(answer.startswith("package "))
            record = Record(doc, bytes.fromhex(answer[8:]))
            entry = self.history.inspect(record)
            previous = self.entries[-1].after if k else self.history.genesis
            self.assertEqual((entry.k, entry.before, entry.after.ordinal),
                             (k, previous.commitment, k + 1))
            self.spent(record.package[HEADER:], k + 1, publication=True)
            self.records.append(record)
            self.entries.append(entry)
            head = binary(entry.after.commitment)
            self.rows["application"] = [dict(app_id=1, root_id=self.rid, app=binary(APP),
                                             count=k + 1, head=head)]
            self.rows["publication"].append(dict(app_id=1, k=binary(index(k)),
                before=binary(entry.before), commitment=head, package=binary(record.package),
                skip=binary(entry.skip)))
            self.root_row["version"] += 1
        # Simulate loss between W's confirmed END and delivery to the publisher.
        return None if k == 2 else answer

    def unchanged(self, expected, *request, owner=None):
        with self.dispatch(request[0]):
            self.check_reply(self.client(owner or self.who, *request), expected)
            self.trace()

    def read(self, k):
        self.unchanged(line("row", self.records[k].package, self.entries[k].skip), "read", APP, k)

    def receive(self, number, k, verdict, flags="f"):
        record, head = self.records[k], self.entries[k].after
        bridge = self.entries[1].skip if number == 2 and k == 2 else "-"
        request = ("receive", *self.readers[number], record.document, record.package, bridge, flags)
        if verdict == "incomplete":
            return self.unchanged(verdict, *request)
        with self.dispatch("receive"):
            self.check_reply(self.client(self.who, *request), verdict)
            self.trace("commit")
            row = self.rows["reader"][number - 1]
            seq = row["version"] + 1
            row.update(version=seq, count=k + 1, commitment=binary(head.commitment),
                       last_ordinal=head.ordinal, records=seq)
            self.rows["reader_record"].append(dict(root_id=self.rid, reader_id=number, seq=seq,
                k=k, ordinal=head.ordinal, commitment=binary(head.commitment),
                document=binary(record.document), package=binary(record.package)))
            if verdict == "bridged":
                row["gaps"] = 1
                self.rows["reader_gap"].append(dict(root_id=self.rid, reader_id=number, seq=seq,
                                                    first_index=1, end_index=2))
            self.root_row["version"] += 1

    def checkpoint(self, number, version, count, prefix, gaps="-"):
        head = self.entries[count - 1].after if count else self.history.genesis
        self.unchanged(line("checkpoint", version, count, head.commitment, head.ordinal + 1,
                            prefix, "-", gaps, version, 0), "checkpoint", *self.readers[number])

    def checkpoints(self):
        self.checkpoint(1, 3, 3, 3)
        self.checkpoint(2, 2, 3, 1, "1:2")
        print("  same count 3, head and next 4; versions/retained 3,2 prefixes 3,1 gap [1,2)")

    def batch(self):
        self.create()
        self.provision(1)
        self.provision(2)
        self.plain(0)
        for k in range(3):
            delivered = self.publish(k)
            self.assertEqual(delivered is None, k == 2)
            self.read(k)  # readers fetch independently, even if the publisher lost its reply
            self.receive(1, k, "linked")
        self.receive(2, 0, "linked")
        self.receive(2, 2, "incomplete")
        self.before_bridge = snapshot(self.cluster)
        self.receive(2, 2, "bridged", "-")
        self.checkpoints()
        self.assertEqual(self.mark(), (0, 16))
        self.assertEqual(len(self.seen), 5)
        print(f"  END {self.log.read().sequence} generation 0 version 16 next 1,4 XMSS 5")

    # Recovery evidence. Read the files again, including the trusted head.
    # Never infer the pre-crash state from the test's saved rows or trace.

    def identity(self, rows, end, installation, binding, pin):
        if not end or installation != self.cluster.installation(self.dir, self.run_dir):
            return False
        root, = rows["root"]
        readers = [(r["root_id"], r["reader_id"], r["app"], r["revision"], r["archive"])
                   for r in rows["reader"]]
        return (binding["pin"] == pin and self.greeting_key == "key " + pin["public_key"][2:]
                and self.greeting_root == "root " + pin["root_id"][2:]
                and all(root[k] == v for k, v in pin.items())
                and root["service"] == binding["service"] == self.service_id() and not root["retired"]
                and root["profile"] == PROFILE and root["revision"] == 2
                and (root["principal"], root["generation"]) == (end["principal"], end["generation"])
                and readers == [(pin["root_id"], i, binary(APP), 2, True) for i in (1, 2)])

    def decide(self):
        # Require explicit clearance at both registers. Check the decision
        # history before even starting a stopped candidate.
        try:
            register = load(self.t / "register")
            if register["retired"] is True:
                return "RETIRE", [], "permanent veto before launch"
            binding = load(self.w / "binding")
            if binding["retired"] is True:
                return "RETIRE", [], "permanent veto before launch"
            if register["retired"] is not False or binding["retired"] is not False:
                return "STOP", [], "no clearance"
            pin = register["pin"]
            enrolled = load(self.log.enrolment)
            tip = self.log.read()
        except (OSError, ValueError, KeyError, TypeError) as error:
            return "STOP", [], type(error).__name__
        primary = self.cluster.exclusive()
        if processes("cylor_service"):
            # The old worker is still between the final read and XMSS. There
            # is no closed candidate and the request is not yet resolved.
            return "STOP", FACTS[1:2] if primary else [], "worker alive"
        self.greeting_key, self.greeting_root, status = self.spawn("checkService", "serve", *FLAGS)
        self.assertEqual(status.split()[0], "stopped")
        self.trace()
        signer = set(processes("cylor_service")) == {self.process.pid}
        original = enrolled["storage"] == self.cluster.storage()
        rows = snapshot(self.cluster)
        current = boundary(rows, self.mark())
        identity = self.identity(rows, tip.last, enrolled["installation"], binding, pin)
        latest = original and not tip.pending and tip.last == current
        facts = [f for f, yes in zip(FACTS, (signer, primary, identity, latest)) if yes]
        if tip.pending:
            return "RETIRE", facts, f"open BEGIN {tip.sequence} {tip.pending}"
        if not original:
            return "STOP", facts, "different storage"
        if not latest:
            return "STOP", facts, "snapshot differs"
        if facts != FACTS:
            return "STOP", facts, "missing " + ",".join(f for f in FACTS if f not in facts)
        return "RECOVER", facts, f"closed END {tip.sequence}"

    def attempt(self, label, expected, bits):
        before = len(self.seen)
        previous = self.process
        decision, facts, reason = self.decide()
        actual = "".join("1" if f in facts else "0" for f in FACTS)
        print(f"  {label}: {actual} {decision} ({reason})")
        self.assertEqual((decision, actual), (expected, bits))
        if decision == "RECOVER":
            self.recover(facts)
        elif decision == "RETIRE":
            self.assertTrue(self.log.read().pending)
            self.retire()
        elif "signer-fenced" in facts:
            # Deliberate refusal probe on a closed socket, outside admission.
            self.check_reply(self.client(self.who, "plain", b"batch", document(4)), "stopped")
            self.trace()
            self.kill()
        else:
            self.assertIs(self.process, previous, "unexpected candidate launch")
        self.assertEqual(len(self.seen), before)
        print("  replacement XMSS 0 through decision")

    def recover(self, facts):
        old = self.rotate(facts)
        self.unchanged("refused", "read", APP, 0, owner=old)
        self.checkpoints()
        for k, record in enumerate(self.records):
            self.read(k)
            self.unchanged(line("package", record.package), "publish", APP, k, record.document)
        self.assertEqual(self.mark(), (1, 17))
        print("  old owner refused, exact retry 0..2, no new reservation")

    def rotate(self, facts):
        old = self.who
        with self.dispatch("recover"):
            self.who = self.owner(self.control("recover", *facts))
            self.assertEqual(self.who[:2], (old[0], old[1] + 1))
            self.assertTrue(self.who[2] != old[2], "token unchanged")
            self.root_row.update(generation=self.who[1], credential=credential(self.who[2]))
            self.root_row["version"] += 1
            self.trace("commit")
        return old

    def retire(self):
        tip = self.log.read()
        register = load(self.t / "register")
        binding = load(self.w / "binding")
        self.assertEqual(register["pin"], binding["pin"])
        save(self.t / "register", dict(register, retired=True))
        veto = ("RETIRE", [], "permanent veto before launch")
        self.assertEqual(self.decide(), veto)  # T alone, before W mirrors it
        save(self.w / "binding", dict(binding, retired=True))
        self.check_reply(self.control("retire"), "retired")
        self.trace("commit")
        self.assertTrue(snapshot(self.cluster)["root"][0]["retired"])
        save(self.w / "cleanup", "retired")
        self.kill()
        self.assertEqual(self.decide(), veto)
        # Cleanup-only reopening. No recovery permit, even with the old SQL.
        if hasattr(self, "backup"):
            self.restore()
            self.assertFalse(snapshot(self.cluster)["root"][0]["retired"])
            self.assertEqual(self.decide(), veto)
        _, _, status = self.spawn("checkService", "serve", *FLAGS)
        self.assertEqual(status.split()[0], "retired")
        self.check_reply(self.client(self.who, "plain", b"batch", document(4)), "retired")
        self.trace()
        self.check_reply(self.control("retire"), "retired")
        self.trace("commit" if hasattr(self, "backup") else "")
        self.assertTrue(snapshot(self.cluster)["root"][0]["retired"])
        save(self.w / "confirmation", "retired")
        self.assertEqual(self.log.read(), tip)
        self.kill()
        print("  T veto, W mirror, reopened retired, SQL retirement confirmed")

    def hold(self, event, *request):
        # No live continuation to END is kept across this interruption.
        self.log.begin(request[0], self.checked())
        self.check_reply(self.control("hold", event, 1), "armed")
        self.waiting = subprocess.Popen(
            [sys.executable, "-B", peer.__file__, "request", self.run_dir / "clients"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, **peer.account("cylor_client"))
        self.addCleanup(self.reap, self.waiting)
        self.waiting.stdin.write((line(*self.who, *request) + "\n").encode())
        self.waiting.stdin.close()
        self.waiting.stdin = None
        self.trace("commit reserved enter" if event == "enter" else "commit", event)

    def interrupt(self):
        self.kill()
        self.assertEqual(self.waiting.communicate(timeout=10)[0], b"")
        self.assertEqual(self.waiting.returncode, 0)

    def take_backup(self):
        self.backup = self.cluster.base / "backup"
        self.backup_to(self.backup)

    def backup_to(self, path):
        self.cluster.run("pg_basebackup", "-h", self.cluster.base, "-U", "postgres",
                         "-D", path, "-c", "fast", "-X", "stream")
        self.assertEqual(self.log.read().last, self.checked())
        print("  DBA physical backup at 0,16")

    def restore(self):
        self.cluster.stop()
        self.cluster.data.rename(self.cluster.base / f"isolated-{time.monotonic_ns()}")
        subprocess.run(["cp", "-a", self.backup, self.cluster.data], check=True,
                       **self.cluster.account)
        self.cluster.start()
        self.assertNotEqual(self.cluster.storage(), load(self.log.enrolment)["storage"])
        self.assertEqual(self.log.read().last, self.checked())
        print("  restored all nine tables and mark match END at 0,16")


class Restart(Drill):
    def test_restart(self):
        start = time.monotonic()
        self.cluster.stop("immediate")
        self.kill()
        self.cluster.start()
        self.attempt("original after replay", "RECOVER", "1111")
        self.plain(4)
        elapsed = time.monotonic() - start
        self.assertEqual(self.mark(), (1, 18))
        self.assertEqual(len(self.seen), 6)
        print(f"  downtime {elapsed:.3f}s through next verified reply")
        self.assertLess(elapsed, 900)

        self.hold("enter", "plain", b"batch", document(5))
        self.assertEqual(self.mark(), (1, 19))
        self.assertEqual(snapshot(self.cluster)["branch"][1]["next_position"], 6)
        self.cluster.stop("immediate")
        self.cluster.start()
        self.attempt("generation 1 paused after check", "STOP", "0100")
        self.interrupt()
        self.attempt("paused worker killed", "RETIRE", "1110")


class MissingBurn(Drill):
    def test_matching_mark(self):
        self.take_backup()
        self.hold("after-commit", "publish", APP, 3, document(4))
        rows = snapshot(self.cluster)
        self.assertEqual(rows["root"][0]["version"], 17)
        self.assertEqual(rows["branch"][1]["next_position"], 5)
        self.assertTrue(rows["publication"] == self.rows["publication"])
        self.assertEqual(self.mark(), (0, 16))
        self.assertEqual(len(self.seen), 5)
        print("  observer saw 0,17 next 1,5 no publication 3, mark 0,16")
        self.interrupt()
        self.restore()
        self.attempt("missing burn", "RETIRE", "1110")
        self.assertEqual(self.decide(), ("RETIRE", [], "permanent veto before launch"))


class MissingReader(Drill):
    def test_missing_gap(self):
        self.take_backup()
        self.kill()
        # Each negative test gets a new attempt and its own stopped process.
        with patch.object(self.cluster, "launched", None):
            self.attempt("DBA launch record withheld", "STOP", "1011")
        register = load(self.t / "register")
        pin = register["pin"]
        last = int(pin["public_key"][-2:], 16) ^ 1
        wrong = dict(pin, public_key=pin["public_key"][:-2] + f"{last:02x}")
        save(self.t / "register", dict(register, pin=wrong))
        self.attempt("different full pin", "STOP", "1101")
        save(self.t / "register", register)
        for path in self.t / "register", self.w:
            offline = path.rename(path.with_suffix(".offline"))
            try:
                self.attempt(f"{path.name} offline", "STOP", "0000")
            finally:
                offline.rename(path)
        with patch.object(self.log, "head", self.w / "unavailable"):
            self.attempt("tip offline", "STOP", "0000")
        log = self.log.log.read_bytes().splitlines(keepends=True)
        # The last END reached the log, but the durable tip still points at BEGIN.
        save(self.w / "old-tip", digest(log[-2]))
        with patch.object(self.log, "head", self.w / "old-tip"):
            self.attempt("interrupted tip update", "STOP", "0000")
        for name, view in [("stale", log[:-2]), ("gap", log[:4] + log[6:])]:
            view_path = self.w / name
            view_path.write_bytes(b"".join(view))
            with patch.object(self.log, "log", view_path):
                self.attempt(name, "STOP", "0000")

        # Simulated loss on this disposable primary only. Even the reader's
        # own count of gaps stays unchanged, as do the mark and root version.
        self.cluster.sql("TRUNCATE cylor.reader_gap")
        rows = snapshot(self.cluster)
        self.assertTrue(rows == dict(self.rows, reader_gap=[]))
        self.assertEqual(self.mark(), (0, 16))
        self.attempt("lost reader gap", "STOP", "1110")

        # Lose the rest of the same advance. Recreate only the archive rows
        # from before the bridge, using the first record still in the database.
        self.cluster.sql("""
            BEGIN;
            CREATE TEMP TABLE earlier AS SELECT * FROM cylor.reader;
            CREATE TEMP TABLE kept AS SELECT * FROM cylor.reader_record
                WHERE reader_id = 1 OR seq = 1;
            UPDATE earlier AS r SET version = 1, count = 1, commitment = k.commitment,
                last_ordinal = k.ordinal, records = 1, gaps = 0
                FROM kept k WHERE r.reader_id = 2 AND k.reader_id = 2;
            TRUNCATE cylor.reader, cylor.reader_record, cylor.reader_gap, cylor.reader_conflict;
            INSERT INTO cylor.reader SELECT * FROM earlier;
            INSERT INTO cylor.reader_record SELECT * FROM kept;
            COMMIT;
        """)
        earlier = dict(self.before_bridge, root=self.rows["root"])
        self.assertTrue(snapshot(self.cluster) == earlier)
        self.assertEqual(self.mark(), (0, 16))
        self.attempt("lost reader advance", "STOP", "1110")
        self.restore()
        self.attempt("intact backup", "STOP", "1110")


if __name__ == "__main__":
    unittest.main(verbosity=2)
