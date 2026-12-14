"""The PostgreSQL backend on a disposable PostgreSQL 17 cluster.

    make -C security postgres

Two parts. `test_contract` runs the shared contract suite in one process on
the real service code, and then verifies everything that the suite's
requests released. The process tests talk to the service over its sockets:
signing, publication, reader policy and conflict evidence, handoff,
SIGKILL, a database outage, failed writes in the signer directory and
retirement. Python checks every signature and package with its own
verifier.

Needs the PostgreSQL 17 server programs: in CYLOR_PG_BIN, on PATH or in
/usr/lib/postgresql/17/bin. Everything lives in one temporary directory.
"""
import fcntl
import os
from pathlib import Path
import select
import shutil
import signal
import socket
import subprocess
import tempfile
import termios
import threading
import time
import unittest

import cylor
from history import History, Record, index
from test_crypto import SECURITY

BIN = SECURITY / "lean/postgres/.lake/build/bin"
SCHEMA = SECURITY / "lean/postgres/schema.sql"
APP, DOC = b"test\0app", b"\xffrecord\0"
FACTS = ["signer-fenced", "primary-exclusive", "identity-matches", "latest"]


def token(value):
    if isinstance(value, bytes):
        return value.hex() or "-"
    return str(value)


def line(*words):
    return " ".join(map(token, words))


def server_programs():
    """The directory of a PostgreSQL 17 `postgres`, `initdb` and `pg_ctl`."""
    found = [os.environ.get("CYLOR_PG_BIN"), shutil.which("postgres"),
             "/usr/lib/postgresql/17/bin/postgres"]
    for candidate in filter(None, found):
        path = Path(candidate)
        program = path if path.name == "postgres" else path / "postgres"
        if not program.exists():
            continue
        version = subprocess.run([program, "--version"], capture_output=True, text=True).stdout
        if version.startswith("postgres (PostgreSQL) 17."):
            return program.parent
    raise RuntimeError("no PostgreSQL 17 server programs found: set CYLOR_PG_BIN")


class Cluster:
    """One primary that listens on a private Unix socket only."""

    account = {}
    socket_mode = "0700"

    def __init__(self, base):
        self.bin, self.base, self.data = server_programs(), base, base / "data"

    def run(self, program, *args):
        result = subprocess.run([self.bin / program, *args], capture_output=True, text=True,
                                **self.account)
        if result.returncode != 0:
            raise RuntimeError(f"{program}: {result.stderr.strip() or result.stdout.strip()}")
        return result.stdout

    def create(self):
        # `trust` is safe here only because the socket directory is private
        # to this user. A deployment authenticates the signer role.
        self.run("initdb", "-D", self.data, "-U", "postgres", "-A", "trust",
                 "--no-instructions", "-E", "UTF8", "--locale=C")
        self.start()
        self.sql("CREATE ROLE cylor_signer LOGIN", db="postgres")
        self.sql("CREATE DATABASE cylor", db="postgres")
        self.run("psql", "-h", self.base, "-U", "postgres", "-d", "cylor", "-X", "-q",
                 "-v", "ON_ERROR_STOP=1", "-v", "signer=cylor_signer", "-f", SCHEMA)

    def start(self):
        options = (f"-c listen_addresses='' -c unix_socket_directories='{self.base}' "
                   f"-c unix_socket_permissions={self.socket_mode}")
        self.run("pg_ctl", "-D", self.data, "-l", self.base / "server.log", "-w",
                 "-o", options, "start")

    def stop(self, mode="fast"):
        self.run("pg_ctl", "-D", self.data, "-m", mode, "-w", "stop")

    def sql(self, statement, db="cylor"):
        return self.run("psql", "-h", self.base, "-U", "postgres", "-d", db, "-X", "-At",
                        "-v", "ON_ERROR_STOP=1", "-c", statement).strip()

    def conninfo(self, user):
        return f"host={self.base} dbname=cylor user={user}"


def reply(s):
    """The one reply line of a connection. Empty when the service went away."""
    data = b""
    while not data.endswith(b"\n"):
        chunk = s.recv(1 << 20)
        if not chunk:
            break
        data += chunk
    return data.decode().rstrip("\n")


def send(path, data, *, timeout=120):
    """Exactly these bytes as one request."""
    with socket.socket(socket.AF_UNIX) as s:
        s.settimeout(timeout)
        s.connect(str(path))
        s.sendall(data)
        return reply(s)


def ask(path, *words, timeout=120):
    """One request line, one reply line."""
    return send(path, line(*words).encode() + b"\n", timeout=timeout)


def unword(word):
    return b"" if word == "-" else bytes.fromhex(word)


class PostgresCase(unittest.TestCase):
    """A private primary and service process, also used by test_postgres_recovery."""

    cluster_type = Cluster
    service_account = {}
    service_flags = ()

    @classmethod
    def setUpClass(cls):
        cls.base = Path(tempfile.mkdtemp(prefix="cylor-pg-"))
        cls.addClassCleanup(shutil.rmtree, cls.base, ignore_errors=True)
        cls.cluster = cls.cluster_type(cls.base)
        # Cleanups run last in, first out: a server that started stops
        # before its directory goes, also when the setup fails half way.
        cls.addClassCleanup(cls.stop_cluster)
        cls.cluster.create()

    @classmethod
    def stop_cluster(cls):
        try:
            cls.cluster.stop("immediate")
        except RuntimeError:
            pass

    def setUp(self):
        self.signer = self.cluster.conninfo("cylor_signer")
        self.dir = self.base / self.id().split(".")[-1]
        self.run_dir = self.base / (self.dir.name + "-run")
        self.run_dir.mkdir()
        self.process = None

    # ---- the service as a process ----

    def spawn(self, exe, mode, *args, run_dir=None):
        self.process = p = subprocess.Popen(
            [BIN / exe, *self.service_flags, mode, self.dir, run_dir or self.run_dir,
             self.signer, *map(token, args)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            **self.service_account)
        self.pending = b""
        self.addCleanup(self.reap, p)
        return self.greeting()

    def greeting(self):
        lines = []
        while not lines or lines[-1] != "listening":
            lines.append(self.printed())
        return lines[:-1]

    def reap(self, p):
        if p.poll() is None:
            p.kill()
        p.communicate(timeout=10)

    def printed(self):
        """The next line of the service. Several can arrive in one read."""
        p = self.process
        while b"\n" not in self.pending:
            if not select.select([p.stdout], [], [], 120)[0]:
                self.fail("the service printed nothing for two minutes")
            chunk = os.read(p.stdout.fileno(), 65536)
            if not chunk:
                self.fail(f"the service stopped: {p.stderr.read().decode()}")
            self.pending += chunk
        text, _, self.pending = self.pending.partition(b"\n")
        return text.decode()

    def kill(self):
        p = self.process
        if p.poll() is not None:
            self.fail(f"the service ended on its own with {p.returncode}: "
                      f"{p.stderr.read().decode().strip()}")
        p.kill()
        self.assertEqual(p.wait(timeout=10), -signal.SIGKILL)

    def client(self, owner, *words):
        return ask(self.run_dir / "clients", *owner, *words)

    def control(self, *words):
        return ask(self.run_dir / "control", *words)

    def owner(self, reply):
        """`owner PRINCIPAL GENERATION TOKEN` as the words a client sends first."""
        word, principal, generation, secret = reply.split(" ")
        self.assertEqual(word, "owner")
        return (int(principal), int(generation), secret)

    def signature(self, key, owner, position):
        reply = self.client(owner, "plain", b"\x01", b"\x02")
        self.assertTrue(reply.startswith("signature "), "expected a signature reply")
        self.assertEqual(cylor.verify(key, b"\x01", b"\x02", bytes.fromhex(reply[10:])),
                         (position,))

    def root_sql(self, column, table="root", more=""):
        return self.cluster.sql(f"SELECT {column} FROM cylor.{table} "
                                f"WHERE root_id = '\\x{self.root}'{more}")

    def branch(self):
        return self.root_sql("next_position", "branch", " AND level = 0")

    def refused_create(self, directory, conninfo):
        result = subprocess.run(
            [BIN / "cylorService", "create", directory, self.run_dir, conninfo, "0", "1"],
            capture_output=True, text=True, timeout=120, **self.service_account)
        self.assertNotEqual(result.returncode, 0)
        return result.stderr


class PostgresBackend(PostgresCase):
    def test_contract(self):
        self.check_contract(self.signer, self.cluster.conninfo("postgres"))

    def check_contract(self, signer, admin, **account):
        work = self.base / "contract"
        work.mkdir(mode=0o700)
        if account:
            shutil.chown(work, user=account["user"])
        result = subprocess.run([BIN / "checkPostgres", signer, admin, work],
                                capture_output=True, text=True, timeout=1800, **account)
        print(result.stdout, end="", flush=True)
        self.assertEqual(result.returncode, 0, result.stderr[-4000:])
        self.assertTrue(result.stdout.rstrip().splitlines()[-1].startswith(
            "PASS  backend contract (PostgreSQL 17, the real service)"))
        plain, records = self.verify_released(work / "released")
        print(f"ok    this model verified {plain} released signatures and {records} "
              "released packages of the suite", flush=True)
        self.assertGreater(plain, 0)
        self.assertGreaterEqual(records, 5)

    def verify_released(self, path):
        """Everything that the suite's requests released, under this model's
        own verifier. The Lean driver wrote down the key, the request and
        the released bytes. No two signatures of a key share a position. A
        record may come twice, as the same bytes: that is a retry."""
        counts = {"plain": 0, "record": 0}
        position = {}
        with open(path) as lines:
            for text in lines:
                kind, key, *words = text.split()
                key = unword(key)
                if kind == "plain":
                    context, document, released = map(unword, words)
                    address = cylor.verify(key, context, document, released)
                    self.assertIsNotNone(address, "a released signature does not verify")
                    ordinal = History(key, b"").ordinal(address)
                    repeat = False
                else:
                    app, k, document, released = unword(words[0]), int(words[1]), *map(unword, words[2:])
                    entry = History(key, app).inspect(Record(document, released))
                    self.assertEqual(entry.k, k)
                    ordinal = entry.after.ordinal
                    repeat = position.get((key, ordinal)) == released
                if not repeat:
                    self.assertNotIn((key, ordinal), position, "one position signed twice")
                    position[key, ordinal] = released
                    counts[kind] += 1
        return counts["plain"], counts["record"]

    def rewind_publication(self, history, entry):
        """Undo the last publication (index > 0) on this disposable root.
        Leave the allocator, root version and readers alone."""
        app_id = int(self.root_sql("app_id", "application", f" AND app = '\\x{history.app.hex()}'"))
        self.cluster.sql(f"""
            BEGIN;
            ALTER TABLE cylor.publication DISABLE TRIGGER publication_rows;
            ALTER TABLE cylor.application DISABLE TRIGGER application_guard;
            DELETE FROM cylor.publication
              WHERE app_id = {app_id} AND k = '\\x{index(entry.k).hex()}';
            UPDATE cylor.application SET count = {entry.k}, head = '\\x{entry.before.hex()}'
              WHERE app_id = {app_id};
            ALTER TABLE cylor.application ENABLE TRIGGER application_guard;
            ALTER TABLE cylor.publication ENABLE TRIGGER publication_rows;
            COMMIT;
        """)

    def check_evidence(self, history, reader, version, first, second):
        """Reconstruct both endpoints from the one SQL row and replay the pair."""
        columns = ["seq", "bridge IS NULL"]
        for side in ("first", "second"):
            columns.extend([f"{side}_k", f"{side}_ordinal", f"encode({side}_commitment, 'hex')",
                            f"encode({side}_document, 'hex')", f"encode({side}_package, 'hex')"])
        row = self.root_sql(", ".join(columns), "reader_conflict", f" AND reader_id = {reader[0]}")
        fields = row.split("|")
        self.assertEqual(len(fields), 12)
        self.assertEqual(fields[:2], [str(version), "t"])
        stored = []
        for start, sent in [(2, first), (7, second)]:
            k, ordinal, commitment, doc, package = fields[start:start + 5]
            record = Record(bytes.fromhex(doc), bytes.fromhex(package))
            self.assertEqual(record, sent)
            entry = history.inspect(record)
            self.assertEqual((int(k), int(ordinal), bytes.fromhex(commitment)),
                             (entry.k, entry.after.ordinal, entry.after.commitment))
            stored.append(record)
        self.assertEqual(history.compare(*stored), "conflict")

    def test_reader_policy(self):
        started = time.monotonic()
        key_line, root_line, first = self.spawn("cylorService", "create", 0, 1)
        key = bytes.fromhex(key_line.removeprefix("key "))
        a, b = History(key, APP), History(key, APP + b"B")
        self.root = a.root.hex()
        self.assertEqual(root_line, "root " + self.root)
        owner = self.owner(first)

        def publish(history, k, document, position):
            answer = self.client(owner, "publish", history.app, k, document)
            self.assertTrue(answer.startswith("package "), answer)
            record = Record(document, bytes.fromhex(answer[8:]))
            entry = history.inspect(record)
            self.assertEqual((entry.k, entry.after.ordinal), (k, position))
            return record, entry

        def reader(number, history, mode):
            answer = self.control("reader", number, history.app, mode)
            self.assertTrue(answer.startswith("reader "), answer)
            return number, answer.split()[1], history.app, mode

        def receive(who, record, verdict, flags="-", bridge="-"):
            actual = self.client(owner, "receive", *who, record.document, record.package,
                                 bridge, flags)
            self.assertEqual(actual, verdict, (who[0], flags))

        def check(who, head, accepted, prefix, *, adopted="-", gaps="-", conflicts=0):
            kept = accepted if who[3] == "archive" else min(accepted, 1)
            expected = line("checkpoint", accepted + conflicts, head.count, head.commitment,
                            head.ordinal + 1, prefix, adopted, gaps, kept, conflicts)
            self.assertEqual(self.client(owner, "checkpoint", *who), expected, who[0])

        # One sequence of signing positions, two independent application indexes.
        a0, start = publish(a, 0, b"A0", 0)
        b0, _ = publish(b, 0, b"B0", 1)
        a1, middle = publish(a, 1, b"A1", 2)
        b1, adopted = publish(b, 1, b"B1", 3)
        a2, end = publish(a, 2, b"A2", 4)
        b2, last = publish(b, 2, b"B2", 5)
        groups = [(reader(i, a, mode), reader(i + 1, b, mode), reader(i + 2, a, mode))
                  for i, mode in [(1, "compact"), (4, "archive")]]
        for full, late, gap in groups:
            number, secret, app, mode = full
            other_mode = "archive" if mode == "compact" else "compact"
            for wrong, record in [((number, secret, b.app, mode), b0),
                                  ((number, secret, app, other_mode), a0),
                                  ((late[0], secret, b.app, mode), b0),
                                  ((gap[0], secret, app, mode), a0)]:
                self.assertEqual(self.client(owner, "checkpoint", *wrong), "refused")
                receive(wrong, record, "refused")
            receive(full, b0, "invalid")
            check(full, a.genesis, 0, 0)
            receive(full, a0, "linked", "f")
            check(full, start.after, 1, 1)
            receive(late, b1, "incomplete", "af")
            check(late, b.genesis, 0, 0)
            receive(gap, a0, "linked", "f")
            # An explicit empty bridge still counts as a bridge for adoption.
            receive(late, b1, "adoption_error", "a", ".")
            receive(late, b1, "adopted", "a")
            check(late, adopted.after, 1, 0, adopted=1)
            receive(full, a1, "linked", "f")
            check(full, middle.after, 2, 2)
            receive(gap, a2, "incomplete", "f", middle.skip)
            check(gap, start.after, 1, 1)
            receive(late, b2, "adoption_error", "a")
            check(late, adopted.after, 1, 0, adopted=1)
            receive(gap, a2, "bridged", bridge=middle.skip)
            check(gap, end.after, 2, 1, gaps="1:2")
            receive(full, a2, "linked", "f")
            check(full, end.after, 3, 3)
            receive(late, b2, "incomplete", "f")
            check(late, adopted.after, 1, 0, adopted=1)
            receive(late, b2, "linked")
            check(late, last.after, 2, 0, adopted=1)

        # The publisher refuses a second document until the injected rewind.
        other_doc = b"different A2"
        self.assertEqual(self.client(owner, "publish", a.app, 2, other_doc), "conflict")
        self.assertEqual(self.branch(), "6")
        self.rewind_publication(a, end)
        other, fork = publish(a, 2, other_doc, 6)
        self.assertEqual(fork.before, end.before)
        self.assertEqual(self.branch(), "7")
        for full, late, gap in groups:
            receive(full, other, "conflict")
            self.check_evidence(a, full, 4, a2, other)
            check(full, end.after, 3, 3, conflicts=1)
            check(late, last.after, 2, 0, adopted=1)
            check(gap, end.after, 2, 1, gaps="1:2")

        self.kill()
        self.spawn("checkService", "serve")
        owner = self.owner(self.control("recover", *FACTS))
        for full, late, gap in groups:
            check(full, end.after, 3, 3, conflicts=1)
            self.check_evidence(a, full, 4, a2, other)
            check(late, last.after, 2, 0, adopted=1)
            check(gap, end.after, 2, 1, gaps="1:2")

        # On the gapped readers the same conflict must never extend coverage.
        # Target the repeated document hash of the incoming record in keep.
        frame = cylor.F(b"history-document-v2", a.root, a.context(fork.k, fork.before),
                        other.document)
        for full, late, gap in groups:
            for fault, reason in [(("evidence", frame), "evidence hash failed"),
                                  (("write",), "lost write"), (("answer",), "lost answer")]:
                self.assertEqual(self.control("fail", *fault), "armed")
                receive(gap, other, "halted")
                self.assertEqual(self.control("status"), f"stopped injected: {reason}")
                self.assertEqual(self.client(owner, "checkpoint", *gap), "stopped")
                committed = fault[0] == "answer"
                if committed:
                    self.check_evidence(a, gap, 3, a2, other)
                else:
                    self.assertEqual(self.root_sql("count(*)", "reader_conflict",
                                                   f" AND reader_id = {gap[0]}"), "0")
                owner = self.owner(self.control("recover", *FACTS))
                check(gap, end.after, 2, 1, gaps="1:2", conflicts=int(committed))
            check(full, end.after, 3, 3, conflicts=1)
            check(late, last.after, 2, 0, adopted=1)
        print(f"ok    six readers on two applications, conflict replay and failures "
              f"({time.monotonic() - started:.2f}s)", flush=True)

    def test_archive_budget(self):
        # Two retained records with a gap and a conflict at index 2.
        # Charge both signed endpoints of the conflict again.
        package = cylor.sizes(0)[1] + 112
        fixed = 2 * 48 + 64 + package
        # The oldest record must travel alone. Leave enough room for the
        # one-byte-over document below to fit the service's request limit.
        first = bytes(range(256)) * 4096
        last, fork = b"L" * (320 << 10), b"F" * (320 << 10)
        limit = 4 * fixed + len(first) + 2 * len(last) + len(fork) + 2 * 48
        key_line, root_line, initial = self.spawn("cylorService", "create", 0, 1,
                                                   "--archive-bytes", limit)
        key = bytes.fromhex(key_line.removeprefix("key "))
        history = History(key, APP)
        self.root = history.root.hex()
        self.assertEqual(root_line, "root " + self.root)
        owner = self.owner(initial)

        def publish(k, doc):
            answer = self.client(owner, "publish", APP, k, doc)
            self.assertTrue(answer.startswith("package "), answer)
            record = Record(doc, bytes.fromhex(answer[8:]))
            self.assertEqual(len(record.package), package)
            entry = history.inspect(record)
            self.assertEqual(entry.k, k)
            return record, entry

        def reader(number, mode):
            answer = self.control("reader", number, APP, mode)
            self.assertTrue(answer.startswith("reader "), answer)
            return number, answer.split()[1], APP, mode

        def receive(who, record, verdict, bridge="-"):
            self.assertEqual(self.client(owner, "receive", *who, record.document,
                                         record.package, bridge, "-"), verdict)

        def snapshot():
            # Include the root version and every column of all four reader tables.
            return [self.root_sql("version")] + [
                self.root_sql(f"jsonb_agg(r ORDER BY {order})", f"{table} r",
                              " AND reader_id = 1")
                for table, order in [("reader", "reader_id"), ("reader_record", "seq"),
                                     ("reader_gap", "seq"), ("reader_conflict", "seq")]]

        def restart(budget):
            self.kill()
            opened = self.spawn("cylorService", "serve", "--archive-bytes", budget)
            self.assertEqual(opened[:2], [key_line, root_line])
            return self.owner(self.control("recover", *FACTS))

        zero, start = publish(0, first)
        one, middle = publish(1, bytes(limit + 1 - 2 * fixed - len(first)))
        two, end = publish(2, last)
        archive, compact = reader(1, "archive"), reader(2, "compact")
        receive(archive, zero, "linked")
        before = snapshot()
        receive(archive, one, "archive-limit")  # exactly one byte over
        self.assertEqual(snapshot(), before)
        self.assertEqual(self.client(owner, "checkpoint", *archive),
                         line("checkpoint", 1, 1, start.after.commitment, 1, 1, "-", "-", 1, 0))
        self.signature(key, owner, 3)

        # The compact reader can take both records. Switch back, bridge the
        # large middle document, and fill the remaining space with evidence.
        receive(compact, zero, "linked")
        receive(compact, one, "linked")
        receive(archive, one, "archive-limit")
        receive(archive, two, "bridged", middle.skip)
        self.rewind_publication(history, end)
        other, _ = publish(2, fork)
        receive(archive, other, "conflict")
        self.check_evidence(history, archive, 3, two, other)
        expected = line("checkpoint", 3, 3, end.after.commitment, 3, 1, "-", "1:2", 2, 1)
        self.assertEqual(self.client(owner, "checkpoint", *archive), expected)
        before = snapshot()
        receive(archive, other, "archive-limit")
        self.assertEqual(snapshot(), before)
        receive(compact, two, "linked")
        self.assertEqual(self.client(owner, "checkpoint", *archive), expected)

        owner = restart(limit - 1)
        before = snapshot()
        self.assertEqual(self.client(owner, "checkpoint", 1, "-", APP, "archive"), "refused")
        self.assertEqual(self.client(owner, "checkpoint", *archive), "archive-limit")
        receive(archive, other, "archive-limit")
        self.assertEqual(snapshot(), before)
        compact_head = line("checkpoint", 3, 3, end.after.commitment, 3, 3, "-", "-", 1, 0)
        self.assertEqual(self.client(owner, "checkpoint", *compact), compact_head)
        self.signature(key, owner, 5)

        owner = restart(limit)
        self.assertEqual(self.client(owner, "checkpoint", *archive), expected)
        self.check_evidence(history, archive, 3, two, other)
        # Simulate same-length damage to the oldest record, leaving the
        # head and byte total intact. Switching back must authenticate it.
        self.assertEqual(self.client(owner, "checkpoint", *compact), compact_head)
        self.cluster.sql("UPDATE cylor.reader_record SET document = set_byte(document, 0, 1) "
                         f"WHERE root_id = '\\x{self.root}' AND reader_id = 1 AND k = 0")
        self.assertEqual(self.client(owner, "checkpoint", *archive), "halted")
        self.assertEqual(self.client(owner, "checkpoint", *archive), "stopped")
        print(f"ok    archive budget {limit} bytes, refusal without writes, live signing, "
              "restart and old record authentication", flush=True)

    def check_slow_client(self):
        """Even with a byte each second, the supervisor gets its turn after ten seconds."""
        with socket.socket(socket.AF_UNIX) as slow, socket.socket(socket.AF_UNIX) as control:
            slow.settimeout(5)
            control.settimeout(5)
            slow.connect(str(self.run_dir / "clients"))
            slow.sendall(b"1 0")

            # On Linux an AF_UNIX stream charges the sender for unread bytes.
            # Wait for the service to read the prefix before queuing status,
            # since it takes control first when both listeners are ready.
            deadline = time.monotonic() + 30
            empty = bytes(4)  # TIOCOUTQ returns a C int
            while fcntl.ioctl(slow, termios.TIOCOUTQ, empty) != empty:
                if time.monotonic() >= deadline:
                    self.fail("service did not read the slow client's prefix")
                time.sleep(0.01)

            started = time.monotonic()
            control.connect(str(self.run_dir / "control"))
            control.sendall(b"status\n")
            while not select.select([slow, control], [], [], 1)[0]:
                if time.monotonic() - started >= 15:
                    self.fail("slow client still waiting after 15 seconds")
                try:
                    slow.sendall(b"0")
                except BrokenPipeError:
                    break  # the service closed between select and send

            self.assertTrue(select.select([slow], [], [], 0)[0],
                            "supervisor answered before the slow client")
            self.assertEqual(reply(slow), "error request took too long")
            self.assertGreater(time.monotonic() - started, 8)
            self.assertEqual(reply(control), "live 1 0")
            self.assertLess(time.monotonic() - started, 15)

    def test_service(self):
        key_line, root_line, first = self.spawn("cylorService", "create", 0, 1)
        key = bytes.fromhex(key_line.removeprefix("key "))
        history = History(key, APP)
        self.root = history.root.hex()
        self.assertEqual(root_line, "root " + self.root)
        o = self.owner(first)
        self.assertEqual(o[:2], (1, 0))
        self.assertEqual(self.control("status"), "live 1 0")

        # Signing needs the owner, its generation and the token of that generation.
        self.signature(key, o, 0)
        for wrong in [(1, 0, "00" * 32), (2, 0, o[2]), (1, 1, o[2])]:
            self.assertEqual(self.client(wrong, "plain", b"\x01", b"\x02"), "refused")
        self.assertEqual(self.branch(), "1")

        # The client socket has no request for a step inside a request, for
        # the storage boundary of a reader or for the supervisor. A zero
        # byte does not cut a line short.
        for words in (["enter"], ["returned", b"\x00"], ["finish"], ["deliver"],
                      ["save", 5, APP, "compact", 0], ["stored", 5, APP, "compact"],
                      ["status"], ["stop"], ["retire"], ["recover", *FACTS],
                      ["handoff", 1, 0, 2], ["reader", 6, APP, "compact"]):
            self.assertEqual(self.client(o, *words), "error unknown request", words)
        cut = line(*o, "plain", b"\x01", b"\x02").encode() + b"\x00 trailing\n"
        self.assertEqual(send(self.run_dir / "clients", cut),
                         "error request is not printable ASCII")
        self.assertEqual(self.control("status"), "live 1 0")
        self.assertEqual(self.branch(), "1")

        self.check_slow_client()

        # A record is committed before its package is released.
        package = self.client(o, "publish", APP, 0, DOC)
        self.assertTrue(package.startswith("package "), package)
        package = bytes.fromhex(package[8:])
        entry = history.inspect(Record(DOC, package))
        self.assertEqual((entry.k, entry.after.ordinal), (0, 1))
        self.assertEqual(self.client(o, "publish", APP, 0, DOC), line("package", package))
        self.assertEqual(self.client(o, "publish", APP, 0, b"other"), "conflict")
        self.assertEqual(self.client(o, "publish", APP, 2, DOC), "refused")
        self.assertEqual(self.client(o, "read", APP, 0), line("row", package, entry.skip))
        self.assertEqual(self.client(o, "read", APP, 1), "none")
        self.assertEqual(self.branch(), "2")

        # A reader checkpoint lives in the same database. Its requests carry
        # the reader's own token next to the owner's.
        made = self.control("reader", 5, APP, "compact")
        self.assertTrue(made.startswith("reader "), made)
        r = made.split(" ")[1]
        self.assertEqual(self.control("reader", 5, APP, "compact"), "refused")
        after = line("checkpoint", 1, 1, entry.after.commitment, 2, 1, "-", "-", 1, 0)
        for wrong in ["00" * 32, o[2], "-"]:
            self.assertEqual(self.client(o, "receive", 5, wrong, APP, "compact", DOC, package,
                                         "-", "f"), "refused")
            self.assertEqual(self.client(o, "checkpoint", 5, wrong, APP, "compact"), "refused")
        self.assertEqual(self.client((2, 0, o[2]), "checkpoint", 5, r, APP, "compact"), "refused")
        # Receive decodes directly to packed bytes. Check the wire grammar
        # and its size errors before the first successful reader write.
        spent = self.root_sql("version")
        for doc, pkg, proof, expected in [
                ("a", package, "-", "error expected hex"),
                ("00AA", package, "-", "error expected hex"),
                (DOC, "g0", "-", "error expected hex"),
                (DOC, package, "ff0", "error expected hex"),
                (DOC, "-", "-", "invalid"),
                (bytes(1048577), package, "-", "error document longer than 1048576 bytes"),
                (DOC, package, bytes(786433), "error bridge longer than 786432 bytes")]:
            self.assertEqual(self.client(o, "receive", 5, r, APP, "compact", doc, pkg,
                                         proof, "f"), expected)
        self.assertEqual(self.root_sql("version"), spent)
        self.assertEqual(self.client(o, "receive", 5, r, APP, "compact", b"other", package,
                                     "-", "-"), "invalid")
        self.assertEqual(self.client(o, "receive", 5, r, APP, "compact", DOC, package, "-", "f"),
                         "linked")
        self.assertEqual(self.client(o, "checkpoint", 5, r, APP, "compact"), after)
        self.assertEqual(self.client(o, "checkpoint", 5, r, APP, "archive"), "refused")
        # A new token for the reader: the earlier one opens nothing.
        renewed = self.control("reader-token", 5, APP, "compact")
        self.assertTrue(renewed.startswith("reader "), renewed)
        self.assertEqual(self.client(o, "checkpoint", 5, r, APP, "compact"), "refused")
        r = renewed.split(" ")[1]
        self.assertEqual(self.client(o, "checkpoint", 5, r, APP, "compact"), after)
        self.assertEqual(self.control("reader-token", 6, APP, "compact"), "refused")

        # A document that no reader request could carry is refused before
        # anything is reserved.
        spent = self.branch()
        self.assertEqual(self.client(o, "publish", APP, 1, bytes(1048577)),
                         "error document longer than 1048576 bytes")
        self.assertEqual(self.client(o, "plain", bytes(4097), b"\x02"),
                         "error context longer than 4096 bytes")
        self.assertEqual(self.branch(), spent)
        # Nor does the supervisor make a reader that no request could name.
        for command in ("reader", "reader-token"):
            self.assertEqual(self.control(command, 7, bytes(4097), "compact"),
                             "error context longer than 4096 bytes")
        self.assertEqual(self.root_sql("count(*)", "reader"), "1")

        # Handoff: the old owner is refused from the moment it commits. A
        # reader keeps its token.
        self.assertEqual(self.control("handoff", 2, 0, 3), "refused")
        new = self.owner(self.control("handoff", 1, 0, 2))
        self.assertEqual(new[:2], (2, 1))
        self.assertEqual(self.client(o, "read", APP, 0), "refused")
        self.assertEqual(self.client(o, "checkpoint", 5, r, APP, "compact"), "refused")
        self.assertEqual(self.control("handoff", 1, 0, 3), "refused")
        self.assertEqual(self.client(new, "read", APP, 0), line("row", package, entry.skip))
        self.assertEqual(self.client(new, "checkpoint", 5, r, APP, "compact"), after)
        o = new

        # One process per signer directory, and `create` never touches a
        # directory that exists.
        other = self.base / "other-run"
        other.mkdir()
        second = subprocess.run([BIN / "cylorService", "serve", self.dir, other, self.signer],
                                capture_output=True, text=True, timeout=60, **self.service_account)
        self.assertNotEqual(second.returncode, 0)
        self.assertIn("cannot lock store", second.stderr)
        image = (self.dir / "current").read_bytes()
        said = self.refused_create(self.dir, self.signer)
        self.assertIn("exists. create never touches an existing signer directory", said)
        self.assertNotIn("create made", said)
        self.assertEqual((self.dir / "current").read_bytes(), image)
        # A `create` that fails after it made its directory says so.
        unused = self.dir.with_name("unused")
        said = self.refused_create(unused, f"host={self.base / 'nowhere'} dbname=cylor")
        self.assertIn(f"create made {unused} and then failed", said)
        self.assertTrue((unused / "current").exists())

        # A killed service comes back stopped. Only the supervisor's four
        # facts start a new generation, and the old token is then refused.
        self.kill()
        _, _, status = self.spawn("cylorService", "serve")
        self.assertTrue(status.startswith("stopped"), status)
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "stopped")
        self.assertEqual(self.control("recover", *FACTS[:3]), "stopped")
        self.assertEqual(self.control("recover", *FACTS[1:]), "stopped")
        new = self.owner(self.control("recover", *FACTS))
        self.assertEqual(new[:2], (2, 2))
        self.assertEqual(self.control("recover", *FACTS), "refused")
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "refused")
        o = new
        second_package = bytes.fromhex(self.client(o, "publish", APP, 1, b"next")[8:])
        self.assertEqual(history.inspect(Record(b"next", second_package)).after.ordinal, 2)

        # The database goes away. The request in progress stops the service
        # and nothing is signed until the database is back and the
        # supervisor recovers.
        self.cluster.stop()
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "halted")
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "stopped")
        self.assertEqual(self.control("recover", *FACTS), "stopped")
        self.assertIn("postgres", self.control("status"))
        self.cluster.start()
        self.assertEqual(self.branch(), "3")
        o = self.owner(self.control("recover", *FACTS))
        self.assertEqual(o[:2], (2, 3))
        self.signature(key, o, 3)

        # The database restarts while the service is idle. A handoff never
        # connects again: the service stops and the owner stays. Only the
        # four facts start the next generation.
        self.cluster.stop()
        self.cluster.start()
        self.assertEqual(self.control("handoff", 2, 3, 4), "stopped")
        self.assertIn("postgres", self.control("status"))
        self.assertEqual(self.root_sql("principal::text || ' ' || generation::text"), "2 3")
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "stopped")
        o = self.owner(self.control("recover", *FACTS))
        self.assertEqual(o[:2], (2, 4))

        # `checkService` is the test build with pause points and failures.
        # First the record of the acknowledged state version cannot be
        # written: the reservation is committed, so position 4 is spent, and
        # the request stops without a signature.
        self.kill()
        self.spawn("checkService", "serve")
        o = self.owner(self.control("recover", *FACTS))
        self.assertEqual(self.control("fail", "mark"), "armed")
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "halted")
        self.assertEqual(self.branch(), "5")
        o = self.owner(self.control("recover", *FACTS))
        self.assertEqual(o[:2], (2, 6))
        self.signature(key, o, 5)

        # SIGKILL between the committed reservation and XMSS. The position
        # is spent, no signature exists, and the next one takes the next
        # position.
        self.assertEqual(self.control("pause", "enter"), "armed")
        replies = []
        waiting = threading.Thread(
            target=lambda: replies.append(self.client(o, "plain", b"\x01", b"\x02")))
        waiting.start()
        self.assertEqual(self.printed(), "paused enter")
        self.assertEqual(self.branch(), "7")
        self.kill()
        waiting.join(timeout=30)
        self.assertEqual(replies, [""])
        self.spawn("cylorService", "serve")
        o = self.owner(self.control("recover", *FACTS))
        self.assertEqual(o[:2], (2, 7))
        self.signature(key, o, 7)

        # Retirement whose write in the signer directory fails. That process
        # signs nothing more and starts nothing again. The directory still
        # holds the seed, and a new process shows it.
        self.kill()
        self.spawn("checkService", "serve")
        self.assertEqual(self.control("fail", "identity"), "armed")
        self.assertEqual(self.control("retire"), "stopped")
        self.assertIn("retirement was not confirmed", self.control("status"))
        self.assertEqual(self.control("recover", *FACTS), "stopped")
        self.assertEqual(self.root_sql("retired"), "f")
        self.kill()
        _, _, status = self.spawn("cylorService", "serve")
        self.assertTrue(status.startswith("stopped"), status)
        o = self.owner(self.control("recover", *FACTS))
        self.assertEqual(o[:2], (2, 8))
        self.signature(key, o, 8)

        # Retirement is recorded in the signer directory first and needs no
        # database. The database is told once it can be reached.
        self.cluster.stop()
        said = self.control("retire")
        self.assertTrue(said.startswith("retired the database was not told"), said)
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "retired")
        self.cluster.start()
        self.assertEqual(self.root_sql("retired"), "f")
        self.assertEqual(self.control("retire"), "retired")
        self.assertEqual(self.control("status"), "retired")
        self.assertEqual(self.root_sql("retired"), "t")

        # A database that forgot the retirement does not bring the root
        # back. The forgetting is simulated: the flag is cleared by SQL
        # with the guards off. A process that starts on a retired directory
        # says that it has not asked the database, and `retire` marks the
        # row again.
        self.kill()
        self.cluster.sql("ALTER TABLE cylor.root DISABLE TRIGGER USER; "
                         f"UPDATE cylor.root SET retired = false WHERE root_id = '\\x{self.root}'; "
                         "ALTER TABLE cylor.root ENABLE TRIGGER USER")
        _, _, status = self.spawn("cylorService", "serve")
        self.assertTrue(status.startswith("retired the database was not asked"), status)
        self.assertEqual(self.control("recover", *FACTS), "retired")
        self.assertEqual(self.client(o, "plain", b"\x01", b"\x02"), "retired")
        self.assertEqual(self.root_sql("retired"), "f")
        self.assertEqual(self.control("retire"), "retired")
        self.assertEqual(self.control("status"), "retired")
        self.assertEqual(self.root_sql("retired"), "t")
        self.assertEqual(self.branch(), "9")


if __name__ == "__main__":
    unittest.main(verbosity=2)
