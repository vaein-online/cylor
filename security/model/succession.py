"""Application decisions for the disposable pilot in SUCCESSION.md.

Only the independent trustee can supply a fresh Register. Use None when
that observation is missing or uncertain. This model has no authentication
transport and grants no permission to start a signer.
"""
from dataclasses import astuple, dataclass

from cylor import F, U32, XMSS_OID, decode_profile, sizes
from history_store import _Store
from profile_defaults import required_positions


APP, CONTEXT, REVISION, PROFILE = b"pilot", b"batch", 2, 0x11


def schedule(remaining, days_left):
    """W counts positions across the whole root, after all burns and skips."""
    depth, width, *_ = decode_profile(PROFILE)
    if (type(remaining) is not int or not 0 < remaining <= width ** depth
            or type(days_left) is not int or days_left <= 0):
        return "stop"
    reserve = required_positions(PROFILE, 3 * (10 + 30))
    return "prepare" if remaining <= reserve or days_left <= 3 else "continue"


def pilot_key(key):
    # Profile 0x11 has one XMSS block after the instance and chain endpoint.
    height = decode_profile(PROFILE)[2]
    return (type(key) is bytes and len(key) == sizes(PROFILE)[0]
            and key[:5] == U32(3) + bytes([PROFILE])
            and key[133:137] == U32(XMSS_OID[height]))


@dataclass(frozen=True)
class Entry:
    """The veto (new=None) and effective cutover share one transition number."""
    number: int
    old: bytes
    new: bytes | None
    reason: str
    app: bytes = APP
    context: bytes = CONTEXT
    revision: int = REVISION


@dataclass(frozen=True)
class Register:
    initial: bytes
    entries: tuple[Entry, ...] = ()

    def valid(self):
        """Every veto is permanent, including one with no successor yet."""
        if not pilot_key(self.initial):
            return False
        key = self.initial
        used = {key}
        for i, row in enumerate(self.entries):
            if (row.number != i // 2 + 1 or row.old != key or row.app != APP
                    or row.context != CONTEXT or row.revision != REVISION):
                return False
            if i % 2 == 0:
                if row.new is not None or row.reason not in (
                        "scheduled", "exhausted", "retired", "compromise"):
                    return False
            else:
                if (row.reason != self.entries[i - 1].reason
                        or not pilot_key(row.new) or row.new in used):
                    return False
                key = row.new
                used.add(key)
        return True


class PinBook(_Store):
    """One reader's permanent log. Keep its archives separate under each full pin."""

    def __init__(self, filename, initial, reader, *, create=False):
        if not pilot_key(initial):
            raise ValueError("expected a complete pilot key")
        self.initial = initial
        identity = F(b"pilot-pins", APP, CONTEXT, U32(REVISION), initial, U32(reader))
        super().__init__(filename, identity, create, [
            """CREATE TABLE decisions (
                number INTEGER, old BLOB, new BLOB, reason TEXT,
                app BLOB, context BLOB, revision INTEGER)"""])

    def saved(self):
        rows = self.db.execute("SELECT * FROM decisions ORDER BY rowid")
        return Register(self.initial, tuple(Entry(*row) for row in rows))

    def current(self, trustee: Register | None):
        """Check again on reopening and at each admission. None means stop."""
        if trustee is None or not trustee.valid() or self.saved() != trustee:
            return None
        return trustee.entries[-1].new if trustee.entries else self.initial

    def confirm(self, offered: Entry, trustee: Register | None):
        """Only the latest confirmed decision can install the missing suffix."""
        if (trustee is None or not trustee.valid() or trustee.initial != self.initial
                or not trustee.entries or offered != trustee.entries[-1]):
            return "refused"
        local = self.saved().entries
        if local != trustee.entries[:len(local)]:
            return "refused"
        if local == trustee.entries:
            return "duplicate"
        with self.db:
            self.db.executemany("INSERT INTO decisions VALUES (?,?,?,?,?,?,?)",
                                (astuple(row) for row in trustee.entries[len(local):]))
        return "stopped" if offered.new is None else "installed"
