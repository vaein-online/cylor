"""Run one external client call at a time against the disposable v1 service."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, replace
import json
import os
from pathlib import Path
import select
import signal
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

import cylor_v1 as api
from test_client import ClientCase
from test_crypto import SECURITY
from test_postgres import FACTS


LINE_LIMIT = 4194304


def read_request(connection, op):
    # Match cylor_sock_line. A buffered readline could silently drop a second
    # line in the same transfer and turn a malformed write into a valid one.
    deadline = time.monotonic() + 10
    request = bytearray()
    while len(request) < LINE_LIMIT:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("test request took too long")
        connection.settimeout(remaining)
        part = connection.recv(LINE_LIMIT - len(request))
        request.extend(part)
        if not part or b"\n" in part:
            break
    if (not request.endswith(b"\n") or request.count(b"\n") != 1
            or request.split(b" ", 4)[3:4] != [op.encode()]):
        raise AssertionError(f"unexpected request for {op}")
    return request


def forward(connection, path, op, withhold):
    request = read_request(connection, op)
    with socket.socket(socket.AF_UNIX) as upstream:
        upstream.settimeout(120)
        upstream.connect(str(path))
        upstream.sendall(request)
        with upstream.makefile("rb") as stream:
            reply = stream.read()
    if not reply.endswith(b"\n") or reply.count(b"\n") != 1:
        raise AssertionError(f"missing or incomplete service reply for {op}")
    if not withhold:
        connection.settimeout(10)
        connection.sendall(reply)
    return reply


def run_peer(command, service, op, *, withhold=False, timeout=250, **args):
    """Only the harness knows the upstream path. Never forward a second attempt."""
    v = service.verifier
    with TemporaryDirectory(prefix="cylor-peer-") as run, socket.socket(socket.AF_UNIX) as listener:
        listener.bind(str(Path(run) / "clients"))
        listener.listen()
        request = dict(op=op, run_dir=run, executable=str(v.executable), key=v.key.hex(),
                       context=v.context.hex(), app=v.app.hex(), principal=service.principal,
                       generation=service.generation, token=service.token.hex(), **args)
        data = json.dumps(request).encode()
        env = dict(PATH=os.environ["PATH"], PYTHONPATH=str(SECURITY / "client"))
        with subprocess.Popen(command, cwd=run, env=env, start_new_session=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL) as peer, ThreadPoolExecutor(1) as pool:
            # Pump both pipes even for inputs and outputs larger than a pipe buffer.
            result = pool.submit(peer.communicate, data, timeout=timeout)
            count, reply = 0, None
            try:
                # Include connections queued just before the program exited.
                while not result.done() or select.select([listener], [], [], 0)[0]:
                    if not select.select([listener], [], [], 0.02)[0]:
                        continue
                    connection, _ = listener.accept()
                    with connection:
                        count += 1
                        if count > 1:
                            raise AssertionError(f"second connection for {op}")
                        reply = forward(connection, service.run_dir / "clients", op, withhold)
                output, _ = result.result()
            finally:
                # On a timeout or relay failure also stop any offline verifier.
                if peer.returncode is None:
                    try:
                        os.killpg(peer.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
        if peer.returncode:
            raise AssertionError(f"{op} peer exited with status {peer.returncode}")
        try:
            return json.loads(output), count, reply
        except ValueError:
            raise AssertionError(f"invalid peer output for {op}") from None


class Relay(unittest.TestCase):
    def test_extra_line(self):
        client, relay = socket.socketpair()
        with client, relay:
            client.sendall(b"1 0 dummy plain - -\n\n")
            with self.assertRaisesRegex(AssertionError, "unexpected request"):
                read_request(relay, "plain")

    def test_partial_request_does_not_reset_deadline(self):
        client, relay = socket.socketpair()
        with client, relay, patch.object(time, "monotonic", side_effect=[0, 1, 11]):
            client.sendall(b"1 ")
            with self.assertRaisesRegex(TimeoutError, "test request took too long"):
                read_request(relay, "plain")


class Comparison(ClientCase):
    def setUp(self):
        super().setUp()
        program = os.environ.get("CYLOR_TEST_PEER")
        self.command = ([Path(program).resolve()] if program else
                        [sys.executable, "-B", SECURITY / "model/client_peer.py"])
        self.service = self.start()

    def check(self, op, expected, *, reader=None, requests=1, withhold=False, service=None, **args):
        if reader is not None:
            args["reader"] = dict(number=reader.number, token=reader.token.hex(), mode=reader.mode)
        result, count, reply = run_peer(self.command, service or self.service, op,
                                        withhold=withhold, **args)
        self.assertEqual(count, requests, op)
        # A failing peer might echo its input. Never print the output or a diff.
        self.assertTrue(json.dumps(result, sort_keys=True) == json.dumps(expected, sort_keys=True),
                        f"unexpected peer result for {op}")
        return reply

    def test_signing(self):
        lost = dict(code="uncertain", may_have_changed=True)
        note = b"\0\xff"
        self.assertEqual(self.branch(), "0")
        reply = self.check("plain", lost, document=note.hex(), withhold=True)
        self.assertTrue(reply.startswith(b"signature "))
        signature = bytes.fromhex(reply[10:].decode())
        self.assertEqual(self.service.verifier.verify(note, signature), (0,))
        self.assertEqual(self.branch(), "1")

        self.check("read", dict(ok=None), index=0)
        reply = self.check("publish", lost, index=0, document="", withhold=True)
        self.assertEqual(self.branch(), "2")
        row = self.service.read(0)
        self.assertEqual(reply, b"package " + row.package.hex().encode() + b"\n")
        self.assertEqual(self.model.inspect(api.Record(b"", row.package)).skip, row.skip)
        self.check("read", dict(code="invalid", may_have_changed=False), index=0, document="00")
        self.check_row(0, row, document="")
        self.assertEqual(self.branch(), "2")
        self.check("publish", dict(ok=row.package.hex()), index=0, document="")
        self.assertEqual(self.branch(), "2")
        self.check("publish", dict(code="conflict", may_have_changed=False), index=0, document="00")
        self.assertEqual(self.service.read(0), row)
        self.assertEqual(self.branch(), "2")

        self.assertEqual(self.control("retire"), "retired")
        self.check("plain", dict(code="retired", may_have_changed=False), document=note.hex())

    def check_row(self, index, row, **args):
        self.check("read", dict(ok=dict(package=row.package.hex(), skip=row.skip.hex())),
                   index=index, **args)

    def test_signing_limits(self):
        for ordinal, size in ((0, 0), (2, 1048576)):
            doc = b"\x00\xff" * (size // 2)
            context = bytes(4096) if size else b""
            app = b"\xff" * 4096 if size else b""
            v = replace(self.service.verifier, context=context, app=app)
            service = replace(self.service, verifier=v)
            for op, status, fields in (("plain", b"signature", {}),
                                       ("publish", b"package", {"index": 0})):
                result, count, reply = run_peer(self.command, service, op, document=doc.hex(), **fields)
                self.assertEqual(count, 1)
                self.assertTrue(reply.startswith(status + b" "))
                raw = bytes.fromhex(reply.split()[1].decode())
                self.assertTrue(result == dict(ok=raw.hex()), f"unexpected peer result for {op}")
                if op == "plain":
                    self.assertEqual(v.verify(doc, raw), (ordinal,))
                    self.error("invalid", replace(v, context=b"wrong").verify, doc, raw)
                else:
                    record = api.Record(doc, raw)
                    self.assertEqual(v.inspect(record).ordinal, ordinal + 1)
                    self.error("invalid", replace(v, app=b"wrong").inspect, record)
                    self.assertEqual(service.read(0).package, raw)
                    self.assertEqual(service.publish(0, doc), raw)
            self.assertEqual(self.branch(), str(ordinal + 2))

    def test_signing_checks(self):
        doc = b"saved\0document"
        refused = replace(self.service, token=bytes(32))
        for op, fields in (("plain", {}), ("publish", {"index": 0})):
            self.check(op, dict(code="refused", may_have_changed=False), service=refused,
                       document=doc.hex(), **fields)
        self.assertEqual(self.branch(), "0")

        v = self.service.verifier
        wrong = replace(v, key=v.key[:-1] + bytes([v.key[-1] ^ 1]))
        missing = replace(v, executable=self.base / "missing")
        for index, (verifier, code) in enumerate(((wrong, "invalid"), (missing, "verifier-failure"))):
            client = replace(self.service, verifier=verifier)
            error = dict(code=code, may_have_changed=True)
            reply = self.check("plain", error, service=client, document=doc.hex())
            self.assertTrue(reply.startswith(b"signature "))
            self.assertEqual(v.verify(doc, bytes.fromhex(reply[10:].decode())), (2 * index,))
            self.assertEqual(self.branch(), str(2 * index + 1))

            reply = self.check("publish", error, service=client, index=index, document=doc.hex())
            self.assertEqual(self.branch(), str(2 * index + 2))
            row = self.service.read(index)
            self.assertEqual(reply, b"package " + row.package.hex().encode() + b"\n")
            self.assertEqual(v.inspect(api.Record(doc, row.package)).ordinal, 2 * index + 1)
            self.check_row(index, row, document=doc.hex())
            self.check("publish", dict(ok=row.package.hex()), index=index, document=doc.hex())
            self.assertEqual(self.branch(), str(2 * index + 2))

    def test_signing_halt_and_exhaustion(self):
        for op, fields in (("plain", {}), ("publish", {"index": 0})):
            self.cluster.stop()
            try:
                self.check(op, dict(code="halted", may_have_changed=True), document="", **fields)
                self.check(op, dict(code="stopped", may_have_changed=False), document="", **fields)
            finally:
                self.cluster.start()
            self.assertEqual(self.branch(), "0")
            principal, generation, token = self.owner(self.control("recover", *FACTS))
            self.service = replace(self.service, principal=principal, generation=generation,
                                   token=bytes.fromhex(token))

        # Use the final position for a recoverable write on this 512-position root.
        for i in range(511):
            self.service.plain(i.to_bytes(2, "big"))
        doc = b"last"
        package = self.service.publish(0, doc)
        self.assertEqual(self.service.verifier.inspect(api.Record(doc, package)).ordinal, 511)
        self.assertEqual(self.branch(), "512")
        exhausted = dict(code="exhausted", may_have_changed=False)
        self.check("plain", exhausted, document="")
        self.check("publish", exhausted, index=1, document="")
        self.check("publish", dict(ok=package.hex()), index=0, document=doc.hex())
        self.assertEqual(self.branch(), "512")

    def checkpoint(self, pair):
        peer, reference = pair
        expected = self.service.checkpoint(reference)
        self.assertEqual(self.service.checkpoint(peer), expected)
        fields = dict(asdict(expected), commitment=expected.commitment.hex(), complete=expected.complete)
        self.check("checkpoint", dict(ok=fields), reader=peer)
        return expected

    def receive(self, pair, record, verdict, bridge=None, *, adopt=False, full=False,
                withhold=False, requests=1):
        peer, reference = pair
        try:
            actual = self.service.receive(reference, record, bridge, adopt=adopt, require_full=full)
            expected = dict(ok=actual)
        except api.Error as error:
            actual = error.code
            expected = dict(code=actual, may_have_changed=error.may_have_changed)
        self.assertEqual(actual, verdict)
        if withhold:
            expected = dict(code="uncertain", may_have_changed=True)
        reply = self.check("receive", expected, reader=peer, withhold=withhold,
                           document=record.document.hex(), package=record.package.hex(),
                           bridge=None if bridge is None else bridge.hex(), adopt=adopt,
                           require_full=full, requests=requests)
        if withhold:
            self.assertEqual(reply, verdict.encode() + b"\n")

    def test_readers_limits(self):
        # Exercise all three maxima together over the real socket. Even a
        # well-sized bridge is wrong for a direct link from genesis.
        pin, doc, bridge = bytes(4096), bytes(1048576), bytes(786432)
        v = replace(self.service.verifier, context=pin, app=pin)
        self.service = replace(self.service, verifier=v)
        record = api.Record(doc, self.service.publish(0, doc))

        def reader(number):
            reply = self.control("reader", number, pin, "compact")
            self.assertTrue(reply.startswith("reader "))
            return api.Reader(number, bytes.fromhex(reply[7:]), "compact")

        pair = reader(1), reader(2)
        before = self.checkpoint(pair)
        self.receive(pair, record, "bad_bridge", bridge)
        self.assertEqual(self.checkpoint(pair), before)
        missing = replace(self.service, verifier=replace(v, executable=self.base / "missing"))
        self.check("receive", dict(code="verifier-failure", may_have_changed=False),
                   service=missing, requests=0, reader=pair[0], document=doc.hex(),
                   package=record.package.hex(), bridge=None, adopt=False, require_full=False)
        self.assertEqual(self.checkpoint(pair), before)
        self.assertEqual(self.branch(), "1")

    def test_readers(self):
        # Only Python publishes. Both programs see the very same packages and skips.
        records, rows = [], []
        for k, doc in enumerate((b"", b"entry\0one", b"\xfftwo")):
            record = api.Record(doc, self.service.publish(k, doc))
            row = self.service.read(k)
            self.assertEqual(row, api.Row(record.package, self.model.inspect(record).skip))
            self.check_row(k, row)
            records.append(record)
            rows.append(row)
        first, middle, last = records
        bridge = rows[1].skip
        compact = self.reader(1, "compact"), self.reader(2, "compact")
        archive = self.reader(3, "archive"), self.reader(4, "archive")
        late = self.reader(5, "archive"), self.reader(6, "archive")

        refused = dict(code="refused", may_have_changed=False)
        self.check("checkpoint", refused, reader=replace(compact[0], token=bytes(32)))
        self.check("checkpoint", refused, reader=replace(compact[0], mode="archive"))
        other_app = replace(self.service, verifier=replace(self.service.verifier, app=b""))
        self.check("checkpoint", refused, reader=compact[0], service=other_app)
        self.assertEqual(self.checkpoint(compact).version, 0)
        self.receive(compact, api.Record(b"changed", first.package), "invalid", requests=0)
        self.receive(compact, first, "linked", full=True, withhold=True)
        before = self.checkpoint(compact)
        self.assertEqual((before.version, before.count, before.verified_prefix, before.conflicts),
                         (1, 1, 1, 0))
        self.assertEqual(before.commitment, self.service.verifier.inspect(first).after)
        self.receive(compact, first, "stale")
        self.receive(compact, last, "gap")
        self.receive(compact, last, "bad_bridge", b"")
        self.receive(compact, last, "incomplete", bridge, full=True)
        self.assertEqual(self.checkpoint(compact), before)
        self.receive(compact, last, "bridged", bridge)
        partial = self.checkpoint(compact)
        for record in records:
            self.receive(archive, record, "linked", full=True)
        full = self.checkpoint(archive)
        self.assertEqual((partial.count, partial.commitment, partial.next_ordinal),
                         (3, full.commitment, full.next_ordinal))
        self.assertEqual((partial.verified_prefix, partial.gaps, partial.retained), (1, ((1, 2),), 1))
        self.assertEqual((full.count, full.verified_prefix, full.gaps, full.retained), (3, 3, (), 3))
        self.receive(compact, middle, "old")
        self.receive(archive, middle, "stale")
        self.assertEqual(self.checkpoint(compact), partial)
        self.assertEqual(self.checkpoint(archive), full)

        fresh = self.checkpoint(late)
        self.receive(late, middle, "authentic")
        self.receive(late, middle, "incomplete", adopt=True, full=True)
        self.receive(late, middle, "adoption_error", b"", adopt=True)
        self.assertEqual(self.checkpoint(late), fresh)
        self.receive(late, middle, "adopted", adopt=True)
        adopted = self.checkpoint(late)
        self.assertEqual((adopted.adopted, adopted.count, adopted.verified_prefix), (1, 2, 0))
        self.receive(late, last, "adoption_error", adopt=True)
        self.receive(late, last, "incomplete", full=True)
        self.assertEqual(self.checkpoint(late), adopted)
        self.receive(late, last, "linked", b"")
        self.assertEqual(self.checkpoint(late), replace(full, version=2, verified_prefix=0,
                                                       adopted=1, retained=2))
        self.assertEqual(self.branch(), "3")

        # Use the backend suite's disposable fork fixture. The alternative
        # at index 2 uses a fresh signing position. Both readers retain 2.
        self.rewind_publication(self.model, self.model.inspect(last))
        other = api.Record(b"alternative", self.service.publish(2, b"alternative"))
        for pair, saved in ((compact, partial), (archive, full)):
            self.receive(pair, other, "conflict")
            self.assertEqual(self.checkpoint(pair), replace(saved, version=saved.version + 1,
                                                            conflicts=1))
        self.assertEqual(self.branch(), "4")
        self.assertEqual(self.control("stop"), "stopped")
        self.check("read", dict(code="stopped", may_have_changed=False), index=0)
