"""Cylor history revision 2. A signed head and a reader's coverage are separate.

This module checks records under a caller-pinned v3 key and application. The
reader and publisher in history_store.py handle persistence for the model.
"""
from dataclasses import dataclass
from secrets import token_bytes
from struct import iter_unpack

from cylor import B, F, MARK, U32, decode_profile, path, sha3_512 as H, sizes, verify


HEADER = 48 + 64
MESSAGE = b"history-message-v2"


def index(k):
    return k.to_bytes(48, "big")


def reserved(context):
    """Keep the two draft namespaces out of the publisher's plain v3 interface."""
    return context.startswith(tuple(B(MARK) + B(t) for t in (b"history-message-v1", MESSAGE)))


def randomized_document(body):
    """The caller must retain these exact bytes for verification and retries."""
    return F(b"history-randomized-v2", token_bytes(32), body)


@dataclass(frozen=True)
class Record:
    document: bytes
    package: bytes


@dataclass(frozen=True)
class Head:
    count: int
    commitment: bytes
    ordinal: int


@dataclass(frozen=True)
class Entry:
    """Locally derived from a signed record. Never accept this from a peer."""
    k: int
    before: bytes
    after: Head
    skip: bytes


class Impossible(ValueError):
    """A valid signature asserts more documents than available addresses."""


class History:
    def __init__(self, pk, app):
        if len(pk) < 5 or pk[:4] != U32(3) or len(pk) != sizes(pk[4])[0]:
            raise ValueError("invalid v3 public key")
        self.pk, self.app = bytes(pk), bytes(app)
        self.root = H(F(b"root", self.pk))
        self.depth, self.width, *_ = decode_profile(pk[4])
        self.capacity = self.width ** self.depth
        self.skip_size = 4 * self.depth + 64
        self.package_size = HEADER + sizes(pk[4])[1]
        self.genesis = Head(0, H(F(b"history-init-v2", self.root, self.app)), -1)

    def context(self, k, before):
        return F(MESSAGE, self.app, index(k), before)

    def exhausted(self, head):
        """The last physical position can arrive before the logical limit."""
        return head.count >= self.capacity or head.ordinal >= self.capacity - 1

    def digest(self, x, document):
        return H(F(b"history-document-v2", self.root, x, document))

    def step(self, address_bytes, x, digest):
        return H(F(b"history-step-v2", self.root, address_bytes, x, digest))

    def ordinal(self, address):
        if len(address) != self.depth:
            raise ValueError("wrong path depth")
        n = 0
        for digit in address:
            if not 0 <= digit < self.width:
                raise ValueError("digit outside slot")
            n = self.width * n + digit
        return n

    def inspect(self, record):
        """Authenticate an endpoint before consulting any reader state or bridge."""
        m, p = record.document, record.package
        if len(p) != self.package_size:
            raise ValueError("wrong package length")
        k, before = int.from_bytes(p[:48], "big"), p[48:HEADER]
        x = self.context(k, before)
        address = verify(self.pk, x, m, p[HEADER:])
        if address is None or (k == 0 and before != self.genesis.commitment):
            raise ValueError("signature or genesis mismatch")
        ordinal = self.ordinal(address)
        if k > ordinal:
            raise Impossible("document number exceeds the physical ordinal")
        a, e = path(address), self.digest(x, m)
        return Entry(k, before, Head(k + 1, self.step(a, x, e), ordinal), a + e)

    def _link(self, head, entry, bridge):
        """Check an already authenticated forward transition in one pass."""
        count = entry.k - head.count
        if count < 0:
            raise ValueError("expected a newer entry")
        # Contradictions between signed endpoints stand on their own. An
        # unnecessary bridge must not change the verdict or become evidence.
        if (entry.after.ordinal - head.ordinal < count + 1
                or (not count and head.commitment != entry.before)):
            return "conflict"
        if bridge is None:
            if count:
                return "gap"
            bridge = b""
        size = self.skip_size
        # Compare by division. A U384 count times size can overflow a machine word.
        if divmod(len(bridge), size) != (count, 0):
            return "bad_bridge"
        if not count:
            return "linked"

        c, previous, ordered = head.commitment, head.ordinal, True
        for offset in range(0, len(bridge), size):
            split = offset + size - 64
            a, e = bridge[offset:split], bridge[split:offset + size]
            digits = tuple(i for (i,) in iter_unpack(">I", a))
            try:
                ordinal = self.ordinal(digits)
            except ValueError:
                return "bad_bridge"
            ordered &= previous < ordinal
            previous = ordinal
            c = self.step(a, self.context(head.count + offset // size, c), e)
        # An untrusted sequence establishes an order violation only if the
        # signed commitment authenticates the entire supplied sequence.
        if c != entry.before:
            return "gap"
        return "bridged" if ordered and previous < entry.after.ordinal else "conflict"

    def compare(self, left, right, bridge=None):
        """Compare signed endpoints, never bare peer-supplied counters or hashes.

        'agree' concerns the committed prefix only. A bridge is always encoded
        in increasing order, even if the arguments arrive in reverse order.
        """
        try:
            a, b = self.inspect(left), self.inspect(right)
        except ValueError:
            return "inconclusive"
        if a.k == b.k:
            return "agree" if a.after == b.after else "conflict"
        if a.k > b.k:
            a, b = b, a
        status = self._link(a.after, b, bridge)
        if status in ("linked", "bridged"):
            return "agree"
        return "conflict" if status == "conflict" else "inconclusive"
