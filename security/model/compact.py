"""Byte counts of signatures sent to a chain: version 3 next to the 256-bit candidate.

    python3 compact.py           # the comparison for profile 0x22
    python3 compact.py 0x11      # another profile byte

    >>> size(4, 0x22).message_record     # 4-byte position, 32-byte disclosure, 2,500-byte XMSS
    2536
    >>> size(3, 0x22).sent(2), size(4, 0x22).sent(2)   # both parent certificates already held
    (9160, 2536)

`size` is arithmetic only. `split`, `sent` and `rebuild` cut and join real signature
bytes, and `verify` picks the verifier from the trusted key. test_profile256.py checks
the arithmetic against serialized signatures of both versions.

A sender leaves out the parent certificates a chain already holds. Which certificates a
chain holds, and what it does on a reorganisation, is decided in chain.py.
"""
import sys
from dataclasses import dataclass

import cylor
import cylor256

DIGEST = {3: 64, 4: 32}                     # bytes per digest
CHAINS = {3: 131, 4: 67}                    # WOTS+ chains: 2 per digest byte, 3 checksum
VERIFIERS = {3: cylor.verify, 4: cylor256.verify}


@dataclass(frozen=True)
class Size:
    version: int
    profile: int
    depth: int
    width: int
    digest: int
    xmss_signature: int
    descriptor: int
    public_key: int
    message_record: int
    child_record: int
    detached: int

    def sent(self, held):
        """Bytes a sender transmits when the chain already holds `held` parent certificates.

        With none held it is the detached signature, profile byte included. Otherwise it
        is the remaining certificates and the message record, with no profile byte.
        """
        assert 0 <= held < self.depth
        if held == 0:
            return self.detached
        return (self.depth - 1 - held) * self.child_record + self.message_record

    def average(self):
        """Bytes per message when one root signs its whole capacity in order."""
        b, total = self.width, self.message_record * self.width ** self.depth
        for level in range(1, self.depth):          # each certificate travels once
            total += self.child_record * b ** level
        total += b                                  # the profile byte, once per root position
        return total / b ** self.depth

    def state_to_verify(self):
        """Bytes of chain state per root to check the next record: the key, and for each parent
        certificate its position and the descriptor it authenticated. Arithmetic only: no
        verifier in this folder works from this smaller state."""
        return self.public_key + (self.depth - 1) * (4 + self.descriptor)

    def state_to_rebuild(self):
        """Bytes of chain state per root to rebuild the detached signature: the key and the
        parent certificates as sent."""
        return self.public_key + (self.depth - 1) * self.child_record


def size(version, profile):
    """Every length follows from the version and the profile byte."""
    n = DIGEST[version]
    d, b, h, s, g = cylor.decode_profile(profile)   # the profile byte reads the same in both
    L = 4 + n + CHAINS[version] * n + h * n         # leaf, randomizer, WOTS+ chains, path
    D = n + (4 + 2 * n) * g                         # endpoint, then g XMSS public keys
    message, child = 4 + n + L, 4 + n + D + L
    return Size(version, profile, d, b, n, L, D, 5 + n + D, message, child,
                1 + (d - 1) * child + message)


def split(version, profile, signature):
    """detached signature -> (parent certificates, message record), or None on a wrong length"""
    z = size(version, profile)
    if len(signature) != z.detached or signature[0] != profile:
        return None
    cut = [1 + k * z.child_record for k in range(z.depth)]
    return [signature[a:a + z.child_record] for a in cut[:-1]], signature[cut[-1]:]


def sent(version, profile, signature, held):
    """The bytes to transmit, cut from a finished signature. No signing happens here."""
    z = size(version, profile)
    assert len(signature) == z.detached and 0 <= held < z.depth
    return signature if held == 0 else signature[1 + held * z.child_record:]


def rebuild(version, profile, held, payload):
    """Held certificates and transmitted bytes -> the detached signature, or None.

    The number of certificates left out follows from the payload length alone.
    """
    z = size(version, profile)
    for count in range(z.depth):
        if len(payload) == z.sent(count):
            break
    else:
        return None
    if count > len(held) or any(len(c) != z.child_record for c in held[:count]):
        return None
    if count == 0:
        return payload if payload[0] == profile else None
    return bytes([profile]) + b"".join(held[:count]) + payload


def verify(PK, context, M, signature):
    """Pick the verifier from the version in the trusted key. Its answer is final:
    a rejected signature is never offered to the verifier of another version."""
    run = VERIFIERS.get(int.from_bytes(PK[:4], "big")) if len(PK) >= 4 else None
    return run(PK, context, M, signature) if run else None


def rows(profile):
    """(label, version 3 value, candidate value) for the comparison table."""
    a, c = size(3, profile), size(4, profile)
    out = [("XMSS signature", a.xmss_signature, c.xmss_signature),
           ("Slot descriptor", a.descriptor, c.descriptor),
           ("Root public key", a.public_key, c.public_key),
           ("Message record", a.message_record, c.message_record),
           ("Child record (parent certificate)", a.child_record, c.child_record),
           ("Detached signature", a.detached, c.detached)]
    for held in range(a.depth):
        what = ("first use" if held == 0 else "steady state" if held == a.depth - 1
                else "rollover of a lower slot")
        out.append((f"Sent with {held} of {a.depth - 1} certificates held: {what}",
                    a.sent(held), c.sent(held)))
    out += [("Average per message over the whole root", a.average(), c.average()),
            ("Outside the payload: root identifier, if carried", a.digest, c.digest),
            ("Chain state per root, enough to verify", a.state_to_verify(), c.state_to_verify()),
            ("Chain state per root, enough to rebuild", a.state_to_rebuild(), c.state_to_rebuild())]
    return out


def main():
    profile = int(sys.argv[1], 16) if len(sys.argv) > 1 else 0x22
    d, b = cylor.decode_profile(profile)[:2]
    print(f"Profile 0x{profile:02x}: {d} level(s) of {b:,} positions. Bytes.")
    print(f"  {'':60} {'v3, 512-bit':>12} {'256-bit':>10} {'ratio':>6}")
    for label, a, c in rows(profile):
        fmt = ",.1f" if isinstance(a, float) else ","
        print(f"  {label:60} {a:>12{fmt}} {c:>10{fmt}} {a / c:>6.2f}")


if __name__ == "__main__":
    main()
