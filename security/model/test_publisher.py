"""Replay actual SQLite publisher boundaries through the pure Lean publisher."""

from functools import cache, partial
import multiprocessing
from pathlib import Path
import sqlite3
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import cylor
from cylor import B, F, MARK, U32, path
import history
from history import History, index
import history_store
from history_store import Publisher

A, BETA = b"app\0", b"app\0\xff"
DOC = b"same\x80\0"


class Interrupted(Exception):
    pass


class ObservedSigner(cylor.Signer):
    """Keep the oracle's actual calls, including calls lost before commit."""

    def __init__(self, *args):
        super().__init__(*args)
        self.calls = []

    def _xmss_sign(self, prefix, i, message):
        self.calls.append(tuple(prefix) + (i,))
        return super()._xmss_sign(prefix, i, message)

    def sign_at(self, address, context, document):
        signature = super().sign_at(address, context, document)
        bottom = 1 + sum(len(self.certs[address[:i], address[i]]) for i in range(len(address) - 1))
        self.observe(f"invoke {signature[bottom:].hex()}",
                     f"message:{path(address).hex()}:{context.hex()}:{document.hex()}")
        return signature


class ObservedConnection(sqlite3.Connection):
    """Observe the activation transaction after SQLite commits it."""

    activated = None

    def __exit__(self, *args):
        result = super().__exit__(*args)
        if self.activated is not None and args[0] is None:
            callback, self.activated = self.activated, None
            callback()
        return result


class ObservedPublisher(Publisher):
    def activated(self):
        if self.fault == "uncertain_activation":
            raise Interrupted()
        self.observe("finish ack", "activated")

    def _boundary(self, event):
        if event == "child_signed":
            address = self._signer.calls[-1]
            cert = self._signer.certs[address[:-1], address[-1]]
            self.observe(self.job + " ack", f"reserved:{path(address).hex()}")
            self.observe(f"invoke {cert.hex()}", f"child:{path(address).hex()}")
            if self.fault != event:
                self.db.activated = self.activated
        elif event == "reserved":
            if self.fault == "uncertain_reserve":
                raise Interrupted()
            prefix, used = self.db.execute(
                "SELECT prefix, used FROM active ORDER BY length(prefix) DESC LIMIT 1"
            ).fetchone()
            self.observe(self.job + " ack", f"reserved:{(prefix + U32(used-1)).hex()}")
        elif event == "committed":
            if self.fault == "uncertain_commit":
                raise Interrupted()
            self.observe("finish ack", "committed")
        if event == self.fault:
            raise Interrupted()


def durable(p):
    for prefix, used, cert in p.db.execute("SELECT * FROM active ORDER BY length(prefix)"):
        yield f"active:{prefix.hex()}:{used}:{(cert or b'').hex()}"
    for row in p.db.execute("SELECT * FROM published ORDER BY app, k"):
        yield "row:" + ":".join(field.hex() for field in row)


class Trace:
    def __init__(self, db, code):
        self.db, self.code = db, code
        self.commands, self.expected = [], []
        self.hashes = {}
        self.open(create=True)
        self.root = History(self.p.pk, A).root

    def open(self, create=False):
        self.p = ObservedPublisher(self.db, bytes([self.code]) * 64, self.code, create=create)
        self.p.observe = self.p._signer.observe = self.observe

    def observe(self, command, result):
        self.commands.append(command)
        self.expected.append([result, *durable(self.p)])

    def hash(self, frame):
        result = cylor.sha3_512(frame)
        self.hashes[frame] = result
        return result

    def inputs(self):
        for x, y in self.hashes.items():
            yield f"hash {x.hex()} {y.hex()}"
        yield f"root {self.code} {self.root.hex()} {A.hex()} {BETA.hex()}"
        yield from self.commands

    def read(self, app, k):
        pair = self.p.recover(app, k)
        reply = "missing" if pair is None else f"recovered:{pair[0].hex()}:{pair[1].hex()}"
        self.observe(f"read {app.hex()} {k}", reply)

    def restart(self, command="interrupt"):
        self.observe(command, "stopped")
        self.p.db.close()
        self.open()
        self.observe("restart", "restarted")

    def request(self, name, k=None, doc=DOC, fault=None):
        p = self.p
        p.job = (f"plain {name.hex()}" if k is None else f"publish {name.hex()} {k}") + f" {doc.hex()}"
        p.fault = fault
        p._signer.calls.clear()
        start = len(self.commands)
        if fault == "rollback_reserve":
            p.db.execute("""CREATE TEMP TRIGGER cancel BEFORE UPDATE ON active
                            BEGIN SELECT RAISE(ROLLBACK, 'reservation rolled back'); END""")
        try:
            if k is None:
                sig = p.plain(name, doc)
                self.observe("finish ack", "plain:" + sig.hex())
            else:
                record = p.publish(name, k, doc)
                command = "deliver" if p._signer.calls else p.job + " ack"
                self.observe(command, f"published:{name.hex()}:{k}:{record.package.hex()}")
            if fault:
                raise AssertionError(f"missed interruption {fault}")
        except sqlite3.IntegrityError as error:
            if fault != "rollback_reserve" or str(error) != "reservation rolled back":
                raise
            self.restart(p.job + " old")
        except Interrupted:
            # At before_commit the transaction has rolled back by this point.
            self.restart({"uncertain_reserve": p.job + " new",
                          "uncertain_activation": "finish new",
                          "before_commit": "finish old",
                          "uncertain_commit": "finish new"}.get(fault, "interrupt"))
        except (ValueError, RuntimeError) as error:
            reason = {"reserved history signing context": "refused",
                      "index outside profile capacity": "refused",
                      "expected the next application index": "refused",
                      "index already committed to another document": "conflict",
                      "exhausted": "exhausted"}.get(str(error))
            if fault or reason is None:
                raise
            self.observe(p.job + " ack", reason)
        calls = [path(a).hex() for a in p._signer.calls]
        reports = [row[0].split(":")[1] for row in self.expected[start:]
                   if row[0].startswith(("message:", "child:"))]
        if calls != reports:
            raise AssertionError(f"XMSS calls {calls} differ from boundary reports {reports}")


def interleave(t):
    t.request(A, 1)  # gap
    t.request(A, 512**2)  # index beyond this profile
    for label in (b"history-message-v1", b"history-message-v2"):
        t.request(B(MARK) + B(label))
        t.request(F(label, A, index(0), bytes(64)))
    t.request(A, 0, fault="rollback_reserve")
    t.request(A, 0, fault="child_signed")  # lose a whole subtree
    t.request(A, 0, fault="uncertain_activation")
    t.request(A, 0, fault="uncertain_reserve")
    t.request(BETA, 0, fault="reserved")
    t.request(A, 0, b"unpublished", fault="signed")
    t.read(A, 0)
    t.request(BETA, 0, fault="before_commit")
    t.read(BETA, 0)
    t.request(A, 0, fault="uncertain_commit")
    t.read(A, 0)
    t.request(BETA, 0)
    t.request(b"standalone")
    t.request(A, 1, b"never committed", fault="before_commit")
    t.read(A, 1)
    t.request(A, 1, b"next", fault="committed")  # acknowledged, lost delivery
    t.request(BETA, 1, b"next")
    t.read(A, 1)
    t.request(A, 1, b"next")
    t.request(A, 0)  # older than the current head
    t.request(A, 0, b"different")
    t.request(BETA, 1, b"different")
    t.request(A, 2)
    t.read(BETA, 0)


def exhaust(t):
    # As in test_history, consume positions with no call or publication.
    for _ in range(511):
        t.request(A, 0, fault="reserved")
    t.request(A, 0)
    t.restart()
    t.request(A, 1)
    t.request(BETA, 0)
    t.request(b"standalone")
    t.read(A, 0)
    t.request(A, 0)
    t.request(A, 0, b"different")


def compare(traces, lines):
    rows = iter(lines)
    count = 0
    for trace in traces:
        for i, (cmd, want) in enumerate(zip(trace.commands, trace.expected)):
            count += 1
            got = next(rows, "").split()
            if want != got:
                tag = f"profile {trace.code:#04x} step {i} {cmd[:40]}"
                for j, (x, y) in enumerate(zip(want, got)):
                    if x != y:
                        offset = next((k for k, (a, b) in enumerate(zip(x, y)) if a != b),
                                      min(len(x), len(y)))
                        raise ValueError(f"{tag} field {j} ({x[:16]}) differs at character {offset}")
                raise ValueError(f"{tag} expected {len(want)} fields, got {len(got)}")
    if next(rows, None) is not None:
        raise ValueError("unexpected extra Lean output")
    return count


def test_publisher():
    traces = []
    # Cache only deterministic test key trees. Every reopen reconstructs a
    # fresh signer, counters and certificate cache from the actual store.
    with TemporaryDirectory() as tmp, patch.object(cylor, "Xmss", cache(cylor.Xmss)), \
         patch.object(sqlite3, "connect", partial(sqlite3.connect, factory=ObservedConnection)), \
         patch.object(history_store, "Signer", ObservedSigner):
        for code, scenario in [(0x10, interleave), (0x00, exhaust)]:
            trace = Trace(Path(tmp) / str(code), code)
            try:
                with patch.object(history, "H", trace.hash):
                    scenario(trace)
            finally:
                trace.p.db.close()
            traces.append(trace)
    data = "".join(line + "\n" for trace in traces for line in trace.inputs())
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "CheckPublisher.lean"],
        cwd=Path(__file__).resolve().parents[1] / "lean", input=data, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout[-3000:])
    lines = result.stdout.splitlines()
    count = compare(traces, lines)
    # Exercise both the observation and durable-state sides of the comparator.
    delivery = next(i for i, line in enumerate(lines) if line.startswith("published:"))
    for field in (0, -1):
        damaged = lines.copy()
        parts = damaged[delivery].split()
        parts[field] = parts[field][:-2]
        damaged[delivery] = " ".join(parts)
        try:
            compare(traces, damaged)
        except ValueError as error:
            if f"step {delivery} " not in str(error):
                raise
        else:
            raise AssertionError("missed truncated package or skip entry")
    print(f"PASS  publisher: {count:,} steps across two SQLite stores, crashes, retries and exhaustion")


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    test_publisher()
