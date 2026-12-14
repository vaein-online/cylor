"""Single-owner SQLite reference stores for history revision 2.

SQLite transactions model local crash recovery. An independent, rollback-protected
authority is still required for deployment. Neither the database nor the model
protects against restoring a whole snapshot, copying the seed or cloning a host.
"""
import os
import sqlite3
from dataclasses import dataclass
from pathlib import Path
from struct import iter_unpack

from cylor import F, Signer, path
from history import HEADER, Head, History, Impossible, Record, index, reserved


class _Store:
    def __init__(self, filename, identity, create, schema):
        # A missing store is never implicitly treated as an empty history.
        if create:
            # Reserve a new local file. Never initialize an existing store in place.
            os.close(os.open(filename, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600))
        target = Path(filename).resolve().as_uri() + "?mode=rw"
        db = self.db = sqlite3.connect(target, uri=True, timeout=0)
        try:
            db.execute("PRAGMA locking_mode = EXCLUSIVE")
            db.execute("PRAGMA synchronous = EXTRA")
            with db:
                db.execute("BEGIN EXCLUSIVE")
                if create:
                    db.execute("CREATE TABLE identity (scope BLOB NOT NULL)")
                    db.execute("INSERT INTO identity VALUES (?)", (identity,))
                    for statement in schema:
                        db.execute(statement)
                if db.execute("SELECT scope FROM identity").fetchall() != [(identity,)]:
                    raise ValueError("wrong store, revision, key or application")
        except BaseException:
            db.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.db.close()


@dataclass(frozen=True)
class Checkpoint:
    head: Head
    adopted_at: int | None
    skipped: tuple[tuple[int, int], ...]  # half-open ranges

    @property
    def verified_prefix(self):
        """Number of consecutive signatures checked starting at genesis."""
        if self.adopted_at is not None:
            return 0
        return self.skipped[0][0] if self.skipped else self.head.count

    @property
    def complete(self):
        return self.verified_prefix == self.head.count


class Reader(_Store):
    """One root and application per store. Compact mode keeps the latest signed
    record, the coverage boundary of each gap and all conflict evidence.
    """

    def __init__(self, filename, history, *, create=False, archive=False):
        self.history = history
        self.archive = archive
        scope = F(b"history-reader-v2", history.pk, history.app, bytes([archive]))
        super().__init__(filename, scope,
                         create, [
            """CREATE TABLE accepted (
                k BLOB PRIMARY KEY, document BLOB, package BLOB,
                adoption INTEGER, gap_start BLOB)""",
            "CREATE INDEX gaps ON accepted(k) WHERE adoption OR gap_start IS NOT NULL",
            """CREATE TABLE conflicts (
                old_doc BLOB, old_pkg BLOB, new_doc BLOB, new_pkg BLOB, bridge BLOB)""",
        ])
        try:
            self.last = self._last()
            self.head = history.inspect(self.last).after if self.last else history.genesis
        except BaseException:
            self.db.close()
            raise

    def _last(self):
        row = self.db.execute(
            "SELECT document, package FROM accepted ORDER BY k DESC LIMIT 1").fetchone()
        return Record(*row) if row else None

    def retained(self, k):
        row = self.db.execute(
            "SELECT document, package FROM accepted WHERE k = ?", (index(k),)).fetchone()
        return Record(*row) if row and row[1] is not None else None

    def checkpoint(self):
        adopted, skipped = None, []
        for k, adoption, start in self.db.execute(
                "SELECT k, adoption, gap_start FROM accepted "
                "WHERE adoption OR gap_start IS NOT NULL ORDER BY k"):
            if adoption:
                adopted = int.from_bytes(k, "big")
            else:
                skipped.append((int.from_bytes(start, "big"), int.from_bytes(k, "big")))
        return Checkpoint(self.head, adopted, tuple(skipped))

    def conflicts(self):
        """Each tuple can be checked again with history.compare(*evidence)."""
        for m, p, other_m, other_p, bridge in self.db.execute("SELECT * FROM conflicts"):
            yield Record(m, p), Record(other_m, other_p), bridge

    def _conflict(self, first, second, proof=None):
        with self.db:
            self.db.execute("INSERT INTO conflicts VALUES (?,?,?,?,?)",
                            (first.document, first.package, second.document,
                             second.package, proof))
        return "conflict"

    def receive(self, record, bridge=None, *, adopt=False, require_full=False):
        """Only linked, adopted and bridged advance the durable head."""
        h = self.history
        try:
            entry = h.inspect(record)
        except Impossible:
            return "impossible"
        except ValueError:
            return "invalid"
        n = self.head.count
        if adopt and (n or not entry.k or bridge is not None):
            raise ValueError("only a fresh reader can adopt a standalone later record")
        if entry.k < n:
            old = self.last if entry.k == n - 1 else self.retained(entry.k)
            if old is None:
                return "old"
            prior = self.head if entry.k == n - 1 else h.inspect(old).after
            if entry.after != prior:
                return self._conflict(old, record)
            return "stale"
        if not n and entry.k and bridge is None:
            if not adopt:
                return "authentic"
            status = "adopted"
        else:
            status = h._link(self.head, entry, bridge)
            if status == "conflict":
                # A contradiction visible from signed endpoints needs no bridge.
                if self.last is None:
                    return "impossible"
                proof = bridge if h._link(self.head, entry, None) == "gap" else None
                return self._conflict(self.last, record, proof)
            if status not in ("linked", "bridged"):
                return status
        if require_full and (status != "linked" or not self.checkpoint().complete):
            return "incomplete"
        with self.db:
            if n and not self.archive:
                # Keep adoption and skipped ranges even after dropping the documents.
                self.db.execute("DELETE FROM accepted WHERE k=? AND NOT adoption "
                                "AND gap_start IS NULL", (index(n - 1),))
                self.db.execute("UPDATE accepted SET document=NULL, package=NULL WHERE k=?",
                                (index(n - 1),))
            self.db.execute("INSERT INTO accepted VALUES (?,?,?,?,?)",
                            (index(entry.k), record.document, record.package, adopt,
                             index(n) if status == "bridged" else None))
        self.head, self.last = entry.after, record
        return status


class Publisher(_Store):
    """One allocator for every application using this root. Supply the same
    external seed on restart. The database stores public outputs and counters.
    """

    def __init__(self, filename, seed, profile, *, create=False):
        self._signer = Signer(seed, profile)
        self.pk = self._signer.PK
        self.depth, self.width = self._signer.params[:2]
        super().__init__(filename, F(b"history-publisher-v2", self.pk), create, [
            "CREATE TABLE active (prefix BLOB PRIMARY KEY, used INTEGER, cert BLOB)",
            "INSERT INTO active VALUES (x'', 0, NULL)",
            """CREATE TABLE published (
                app BLOB, k BLOB, commitment BLOB, package BLOB, skip BLOB,
                PRIMARY KEY (app, k))""",
        ])
        # Restore exact active certificates. Never invoke parent XMSS on restart.
        for prefix, cert in self.db.execute("SELECT prefix, cert FROM active WHERE cert IS NOT NULL"):
            a = self._digits(prefix)
            self._signer.certs[a[:-1], a[-1]] = cert

    @staticmethod
    def _digits(prefix):
        return tuple(i for (i,) in iter_unpack(">I", prefix))

    def _boundary(self, event):
        """Tests may interrupt the signer at these commit boundaries."""

    def _reserve(self):
        while True:
            prefix, i = self.db.execute(
                "SELECT prefix, used FROM active ORDER BY length(prefix) DESC LIMIT 1"
            ).fetchone()
            a = self._digits(prefix)
            if i == self.width:
                if not a:
                    raise RuntimeError("exhausted")
                with self.db:
                    self.db.execute("DELETE FROM active WHERE prefix=?", (prefix,))
                del self._signer.certs[a[:-1], a[-1]]
                continue
            with self.db:
                self.db.execute("UPDATE active SET used=used+1 WHERE prefix=?", (prefix,))
            child = a + (i,)
            if len(child) == self.depth:
                self._boundary("reserved")
                return child
            # If activation fails, the entire reserved subtree stays spent.
            cert = self._signer.child_record(a, i)
            self._boundary("child_signed")
            with self.db:
                self.db.execute("INSERT INTO active VALUES (?,0,?)", (path(child), cert))

    def plain(self, context, document):
        if reserved(context):
            raise ValueError("reserved history signing context")
        return self._signer.sign_at(self._reserve(), context, document)

    def recover(self, app, k):
        """Return the exact committed (package, skip) pair, or None."""
        return self.db.execute("SELECT package, skip FROM published WHERE app=? AND k=?",
                               (app, index(k))).fetchone()

    def publish(self, app, k, document):
        """Use (root, app, k) as an idempotency key, including after lost delivery."""
        h = History(self.pk, app)
        if not 0 <= k < h.capacity:
            raise ValueError("index outside profile capacity")
        saved = self.recover(app, k)
        if saved is not None:
            package, skip = saved
            x = h.context(k, package[48:HEADER])
            if h.digest(x, document) != skip[-64:]:
                raise ValueError("index already committed to another document")
            return Record(document, package)
        last = self.db.execute(
            "SELECT k, commitment FROM published WHERE app=? ORDER BY k DESC LIMIT 1",
            (app,)).fetchone()
        expected = int.from_bytes(last[0], "big") + 1 if last else 0
        if k != expected:
            raise ValueError("expected the next application index")
        c = last[1] if last else h.genesis.commitment
        x = h.context(k, c)
        a = self._reserve()
        signature = self._signer.sign_at(a, x, document)
        self._boundary("signed")
        e = h.digest(x, document)
        package = index(k) + c + signature
        with self.db:
            self.db.execute("INSERT INTO published VALUES (?,?,?,?,?)",
                            (app, index(k), h.step(path(a), x, e), package, path(a) + e))
            self._boundary("before_commit")
        self._boundary("committed")
        return Record(document, package)
