"""Application v1 against both published vectors and a private PostgreSQL 17 service."""
from dataclasses import replace
from pathlib import Path
import socket
import subprocess
import unittest
from unittest.mock import patch

import cylor
import cylor_v1 as api
import example
import history
import history_store
import test_packages
import test_signing
from test_crypto import ROOT_ID, SECURITY
from test_postgres import PostgresCase


REF = SECURITY / "lean/crypto/.lake/build/bin/cylorRef"


class Outcomes:
    def error(self, code, call, *args, changed=False, **kwargs):
        with self.assertRaises(api.Error) as caught:
            call(*args, **kwargs)
        self.assertEqual(caught.exception.code, code)
        self.assertEqual(caught.exception.may_have_changed, changed)

    def endpoint(self, verifier, model, record):
        entry = model.inspect(record)
        self.assertEqual(verifier.inspect(record), api.Endpoint(
            entry.k, entry.before, entry.after.commitment, entry.after.ordinal))
        return entry


class Vectors(Outcomes, unittest.TestCase):
    def test_detached(self):
        signer = cylor.Signer(test_signing.MASTER, 0x22)
        self.assertEqual(signer.R, ROOT_ID)
        v = api.Verifier(executable=REF, key=signer.PK, context=example.CONTEXT, app=b"")
        doc = bytes(4)
        signature = signer.sign(v.context, doc)
        self.assertEqual(cylor.sha512(signature).hex(), test_signing.PUBLISHED)
        self.assertEqual(example.verify_note(v, doc, signature), (0, 0, 0))
        self.assertEqual(v.verify(doc, signature), cylor.verify(v.key, v.context, doc, signature))
        self.error("invalid", replace(v, context=b"").verify, doc, signature)
        self.error("invalid", v.verify, doc, signature[:-1])

    def test_history(self):
        t = test_packages.fixture()
        self.assertEqual(t.h.genesis.commitment.hex(), test_packages.C0)
        self.assertEqual(cylor.sha512(t.rows[0].package).hex(), test_packages.PACKAGE0)
        self.assertEqual(t.heads[-1].commitment.hex(), test_packages.C7)
        v = api.Verifier(executable=REF, key=t.h.pk, context=b"", app=t.h.app)

        def record(row):
            return api.Record(row.document, row.package)

        rows = list(map(record, t.rows))
        endpoint, verdict = example.check_history(v, rows, t.skips[1])
        self.assertEqual(endpoint.after, t.heads[3].commitment)
        self.assertEqual(verdict, t.h.compare(rows[0], rows[2], t.skips[1]))
        for k, r in enumerate(rows):
            self.endpoint(v, t.h, r)
            self.assertEqual(v.compare(rows[0], r, b"".join(t.skips[1:k])), "agree")
        self.error("inconclusive", v.compare, rows[0], rows[-1])
        self.error("conflict", v.compare, rows[3], record(t.other3))
        self.error("impossible", v.inspect, record(t.impossible))
        self.error("invalid", v.inspect, record(t.legacy))
        self.error("invalid", replace(v, app=b"").inspect, rows[0])
        self.error("inconclusive", replace(v, app=b"").compare, rows[0], rows[1])


class ClientCase(Outcomes, PostgresCase):
    """Provision the same service and pins for in-process and external clients."""

    def start(self):
        key_line, root_line, first = self.spawn("cylorService", "create", 0, 1)
        key = bytes.fromhex(key_line.removeprefix("key "))
        self.model = history.History(key, example.APP)
        self.root = self.model.root.hex()
        self.assertEqual(root_line, "root " + self.root)
        principal, generation, token = self.owner(first)
        v = api.Verifier(executable=REF, key=key, context=example.CONTEXT, app=example.APP)
        return api.Service(verifier=v, run_dir=self.run_dir, principal=principal,
                           generation=generation, token=bytes.fromhex(token))

    def reader(self, number, mode):
        reply = self.control("reader", number, example.APP, mode)
        self.assertTrue(reply.startswith("reader "))
        return api.Reader(number, bytes.fromhex(reply[7:]), mode)


class Application(ClientCase):
    def test_example(self):
        service = self.start()
        reader = self.reader(1, "compact")
        v = service.verifier
        self.assertIsNone(service.read(0))
        self.error("refused", replace(service, token=bytes(32)).plain, b"")
        self.error("refused", service.checkpoint, replace(reader, token=bytes(32)))
        self.error("refused", service.checkpoint, replace(reader, mode="archive"))
        self.error("refused", replace(service, verifier=replace(v, app=b"")).checkpoint, reader)
        self.assertFalse(service.token.hex() in repr(service) or reader.token.hex() in repr(reader))

        note, signature, records, bridge = example.online(service, reader)
        for k, record in enumerate(records):
            entry = self.endpoint(v, self.model, record)
            self.assertEqual(entry.after.ordinal, k + 1)
            self.assertEqual(service.read(k), api.Row(record.package, entry.skip))

        with history_store.Reader(self.base / "oracle", self.model, create=True) as oracle:
            self.assertEqual(oracle.receive(records[0], require_full=True), "linked")
            self.assertEqual(oracle.receive(records[2], bridge), "bridged")
            cp = oracle.checkpoint()
            self.assertEqual(service.checkpoint(reader), api.Checkpoint(
                2, cp.head.count, cp.head.commitment, cp.head.ordinal + 1, cp.verified_prefix,
                cp.adopted_at, cp.skipped, 1, 0))
            self.assertFalse(cp.complete)

        archive = self.reader(2, "archive")
        self.assertEqual(service.receive(archive, records[0], b"", require_full=True), "linked")
        before = service.checkpoint(archive)
        self.error("gap", service.receive, archive, records[2])
        self.error("bad_bridge", service.receive, archive, records[2], b"")
        self.error("incomplete", service.receive, archive, records[2], bridge, require_full=True)
        self.assertEqual(service.checkpoint(archive), before)
        for record in records[1:]:
            self.assertEqual(service.receive(archive, record, require_full=True), "linked")
        full = service.checkpoint(archive)
        self.assertTrue(full.complete)
        self.assertEqual((full.count, full.retained, full.commitment), (3, 3, cp.head.commitment))

        late = self.reader(3, "compact")
        self.error("authentic", service.receive, late, records[1])
        self.error("incomplete", service.receive, late, records[1], adopt=True, require_full=True)
        self.assertEqual(service.receive(late, records[1], adopt=True), "adopted")
        self.assertEqual(service.checkpoint(late).adopted, 1)
        self.assertFalse(service.checkpoint(late).complete)
        self.assertEqual(self.control("stop"), "stopped")
        self.error("stopped", service.read, 0)
        self.kill()

        address = example.verify_note(v, note, signature)
        endpoint, verdict = example.check_history(v, records, bridge)
        self.assertEqual(address, cylor.verify(v.key, v.context, note, signature))
        self.assertEqual(address, (0,))
        self.assertEqual(endpoint.after, full.commitment)
        self.assertEqual(verdict, self.model.compare(records[0], records[2], bridge))
        self.error("inconclusive", v.compare, records[0], records[2])
        wrong = replace(v, key=v.key[:-1] + bytes([v.key[-1] ^ 1]))
        self.error("invalid", wrong.verify, note, signature)
        self.error("invalid", wrong.inspect, records[0])
        self.error("inconclusive", wrong.compare, records[0], records[1])
        self.error("unavailable", service.read, 0)

    def lose_reply(self, operation, *args):
        # Drain the actual committed reply, recording it only in the test.
        # The application gets EOF. A second connection would be counted too.
        lost = []

        class DropReply(socket.socket):
            def recv(self, size):
                data = bytearray()
                while part := super().recv(size):
                    data.extend(part)
                lost.append(bytes(data))
                return b""

        with patch.object(socket, "socket", DropReply):
            self.error("uncertain", operation, *args, changed=True)
        self.assertEqual(len(lost), 1)
        return lost[0]

    def test_delivery(self):
        service = self.start()
        doc = b"to retain"
        reply = self.lose_reply(service.plain, doc)
        self.assertTrue(reply.startswith(b"signature "))
        self.assertEqual(service.verifier.verify(doc, bytes.fromhex(reply[10:].decode())), (0,))
        self.assertEqual(self.branch(), "1")
        reply = self.lose_reply(service.publish, 0, doc)
        self.assertEqual(self.branch(), "2")
        package = service.read(0).package
        self.assertEqual(reply, b"package " + package.hex().encode() + b"\n")
        self.assertEqual(service.publish(0, doc), package)
        self.error("conflict", service.publish, 0, doc + b"!")
        self.assertEqual(self.branch(), "2")
        self.assertEqual(service.read(0).package, package)
        reader = self.reader(1, "compact")
        record = api.Record(doc, package)
        self.assertEqual(self.lose_reply(service.receive, reader, record), b"linked\n")
        saved = service.checkpoint(reader)
        self.assertEqual((saved.version, saved.count, saved.verified_prefix), (1, 1, 1))
        self.assertEqual(saved.commitment, service.verifier.inspect(record).after)
        self.error("stale", service.receive, reader, record)
        self.assertEqual(service.checkpoint(reader), saved)
        self.assertEqual(self.control("retire"), "retired")
        self.error("retired", service.plain, doc)

    def test_boundaries(self):
        normal = self.start()
        large = bytes(4096)
        v = replace(normal.verifier, context=large, app=large)
        client = replace(normal, verifier=v)
        doc = bytes(1048576)
        bridge = bytes(786432)
        signature = client.plain(doc)
        self.assertEqual(v.verify(doc, signature), (0,))
        record = api.Record(doc, client.publish(0, doc))
        reply = self.control("reader", 1, large, "compact")
        self.assertTrue(reply.startswith("reader "))
        reader = api.Reader(1, bytes.fromhex(reply[7:]), "compact")
        self.error("bad_bridge", client.receive, reader, record, bridge)
        self.assertEqual(client.checkpoint(reader).count, 0)

        with patch.object(api.Service, "_exchange", side_effect=AssertionError):
            for name in ("context", "app"):
                self.assertRaises(ValueError, replace, v, **{name: large + b"x"})
            self.assertRaises(ValueError, client.plain, doc + b"x")
            self.assertRaises(ValueError, client.publish, 1, doc + b"x")
            self.assertRaises(ValueError, client.receive, reader, record, bridge + b"x")
            self.assertRaises(ValueError, v.compare, record, record, bridge + b"x")
            self.assertRaises(ValueError, v.verify, doc, signature + b"x")
            self.assertRaises(ValueError, v.inspect, replace(record, package=record.package + b"x"))

        missing = replace(v, executable=self.base / "missing")
        self.error("verifier-failure", missing.verify, doc, signature)
        blocked = replace(client, verifier=missing)
        self.error("verifier-failure", blocked.receive, reader, record)
        self.error("verifier-failure", blocked.publish, 1, b"", changed=True)
        self.assertEqual(client.read(1).package, client.publish(1, b""))
        self.assertEqual(self.branch(), "3")


class Protocol(Outcomes, unittest.TestCase):
    @staticmethod
    def layout(profile):
        # Only a layout fixture. It cannot verify a signature.
        _, _, h, _, blocks = cylor.decode_profile(profile)
        block = cylor.U32(cylor.XMSS_OID[h]) + bytes(128)
        key = cylor.U32(3) + bytes([profile]) + bytes(128) + block * blocks
        return api.Verifier(executable=REF, key=key, context=b"", app=b"")

    def setUp(self):
        self.v = self.layout(0)
        self.client = api.Service(verifier=self.v, run_dir=Path("/unused"), principal=1,
                                  generation=0, token=bytes(32))
        self.reader = api.Reader(2, bytes(32), "compact")

    def test_profiles_and_inputs(self):
        for p in range(256):
            layout = self.layout(p)._layout
            model = history.History(self.layout(p).key, b"")
            self.assertEqual((layout.signature, layout.package, layout.skip, layout.capacity),
                             (cylor.sizes(p)[1], model.package_size, model.skip_size, model.capacity))
        for key in (b"", bytes(64), self.v.key[:-1], cylor.U32(2) + self.v.key[4:],
                    self.v.key[:133] + bytes(132)):
            self.assertRaises(ValueError, replace, self.v, key=key)
        for index in (-1, 1 << 384, True, "0\n"):
            self.assertRaises(ValueError, self.client.read, index)
        self.assertRaises(ValueError, replace, self.client, token=b"")
        self.assertRaises(ValueError, replace, self.reader, mode="archive\n")
        self.assertRaises(ValueError, replace, self.v, timeout=float("nan"))

    def test_configuration(self):
        for bad in (None, b"raw", "", Path("bad\0path")):
            self.assertRaises(ValueError, replace, self.v, executable=bad)
            self.assertRaises(ValueError, replace, self.client, run_dir=bad)
        self.assertRaises(ValueError, replace, self.client, verifier=None)
        self.assertRaises(ValueError, replace, self.client, max_checkpoint_bytes=0)
        self.assertEqual(replace(self.client, run_dir="/unused").run_dir, Path("/unused"))
        self.assertEqual(replace(self.v, executable=str(REF)).executable, REF)

    @patch("socket.socket")
    def test_service_replies(self, connect):
        sock = connect.return_value.__enter__.return_value

        def reply(data):
            sock.recv.side_effect = [data, b""]

        for code in ("stopped", "refused", "retired", "busy", "halted", "exhausted"):
            reply(code.encode() + b"\n")
            self.error(code, self.client.plain, b"", changed=code == "halted")
        reply(b"archive-limit\n")
        self.error("archive-limit", self.client.checkpoint, self.reader)
        for raw in (b"", b"refused", b"refused\nextra\n", b"\xff\n", b"signature 00\n",
                    b"signature " + b"GG" * 9161 + b"\n", b"invalid\n", b"signature  ab\n"):
            reply(raw)
            self.error("uncertain", self.client.plain, b"", changed=True)
        sock.recv.side_effect = TimeoutError
        self.error("uncertain", self.client.publish, 0, b"", changed=True)
        for raw in (b"none", b"none extra\n", b"row 00 00\n", b"none\r\n"):
            reply(raw)
            self.error("uncertain", self.client.read, 0)
        checkpoint = b"checkpoint 2 3 " + b"00" * 64 + b" 3 1 - 1:2 1 0\n"
        reply(checkpoint)
        small = replace(self.client, max_checkpoint_bytes=len(checkpoint) - 1)
        self.error("checkpoint-limit", small.checkpoint, self.reader)
        reply(checkpoint)
        exact = replace(self.client, max_checkpoint_bytes=len(checkpoint))
        self.assertEqual(exact.checkpoint(self.reader).gaps, ((1, 2),))
        for tail in (b"3 3 - 1:2 1 0", b"3 1 - 1:3 1 0", b"3 1 - 1:2 1", b"3 1 - 1 1 0"):
            reply(b"checkpoint 2 3 " + b"00" * 64 + b" " + tail + b"\n")
            self.error("uncertain", self.client.checkpoint, self.reader)

    @patch("socket.socket")
    @patch.object(api.Verifier, "inspect")
    def test_reader_outcomes(self, inspect, connect):
        sock = connect.return_value.__enter__.return_value
        for code in ("conflict", "invalid", "impossible", "adoption_error", "old", "stale",
                     "gap", "incomplete", "authentic", "bad_bridge", "archive-limit"):
            sock.recv.side_effect = [code.encode() + b"\n", b""]
            self.error(code, self.client.receive, self.reader, api.Record(b"", b""),
                       changed=code == "conflict")
        for raw in (b"linked", b"bridged\n", b"linked extra\n", b"valid 0\n"):
            sock.recv.side_effect = [raw, b""]
            self.error("uncertain", self.client.receive, self.reader, api.Record(b"", b""),
                       require_full=True, changed=True)

        for reply, index, bridge, adopt in [
            (b"linked", 1, bytes(68), False),
            (b"adopted", 1, b"", True),
            (b"adopted", 0, None, True),
            (b"bridged", 1, b"x", False),
            (b"bridged", 1, bytes(136), False),
        ]:
            inspect.return_value = api.Endpoint(index, bytes(64), bytes(64), index)
            sock.recv.side_effect = [reply + b"\n", b""]
            self.error("uncertain", self.client.receive, self.reader, api.Record(b"", b""),
                       bridge, adopt=adopt, changed=True)

    @patch("subprocess.run")
    def test_verifier_replies(self, run):
        sig = bytes(9161)
        record = api.Record(b"", bytes(9273))
        for raw in (b"", b"valid 0", b"valid 0\ninvalid\n", b"valid 1\n", b"valid 0/0\n",
                    b"valid 00\n", b"valid +0\n", b"valid 512\n", b"invalid extra\n"):
            run.return_value.stdout = raw
            self.error("verifier-failure", self.v.verify, b"", sig)
        for raw in (b"valid 0\n", b"verified 0 00 00 1\n", b"agree", b"unknown\n"):
            run.return_value.stdout = raw
            self.error("verifier-failure", self.v.inspect, record)
            self.error("verifier-failure", self.v.compare, record, record)
        for failure in (subprocess.CalledProcessError(1, "offline"),
                        subprocess.TimeoutExpired("offline", 1)):
            run.side_effect = failure
            self.error("verifier-failure", self.v.verify, b"", sig)
