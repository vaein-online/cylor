"""The estimates of bounds.py at 32-byte digests, next to the 64-byte ones.

    python3 bounds256.py
    python3 bounds256.py --chosen     # reuse when the attacker picks a message (1 min)

    >>> floors(256)[0][1] < 128 < floors(512)[0][1]     # one XMSS key
    True

Same formulas as bounds.py, evaluated at n = 256 bits instead of 512. All figures are
log2 of work. They are conditional estimates: the generic figures use no weakness of a
hash beyond its block-by-block structure, and the floors are where the historical heuristic
sum reaches one. No security level follows from them (see
../../docs/cylor-xmss-256.md).
"""
import sys
from contextlib import contextmanager

import bounds


@contextmanager
def digest_bits(n):
    """Evaluate bounds.py at another digest size, then put its constants back."""
    saved = bounds.N_BITS, bounds.H, bounds.SQRT_H
    bounds.N_BITS, bounds.H, bounds.SQRT_H = n, 2.0 ** n, 2.0 ** (n // 2)
    try:
        yield
    finally:
        bounds.N_BITS, bounds.H, bounds.SQRT_H = saved


def generic(n):
    """(what, classical, quantum) for n-bit hashes. Quantum: Grover iterations.

    The many-signature rows count one target per signature and assume they all pool, which
    an iterated hash allows once messages span enough blocks."""
    rows = [("one target: a chain value, tree node, message digest or disclosure", n, n / 2),
            ("a collision in the root identifier, chosen by the key owner", n / 2, n / 3)]
    for t in (20, 40, 64):
        rows.append((f"message digests, 2^{t} signatures public on the chain", n - t, (n - t) / 2))
    return rows


USE = [("one XMSS key, 1,024 signatures", 1, 1024),
       ("one root, profile 0x22, 2^20 messages", bounds.usage(0x22, 20)[2], 1024),
       ("one root, profile 0x22, all 2^33 messages", bounds.usage(0x22, 33)[2], 1024),
       ("2^30 roots of 2^20 messages each", 2 ** 30 * bounds.usage(0x22, 20)[2], 1024)]


def floors(n):
    """(what, log2 quantum queries at which the heuristic sum reaches 1)"""
    with digest_bits(n):
        return [(what, bounds.crossing(keys, qs)) for what, keys, qs in USE]


def reuse():
    """(messages signed at one position, median log2 hash trials to forge at 64, at 32 bytes)"""
    return [(t, bounds.reuse_cost(t), bounds.reuse_cost(t, 64)) for t in (2, 3, 4)]


def main():
    if sys.argv[1:] == ["--chosen"]:
        c5, c2 = bounds.reuse_cost_chosen(), bounds.reuse_cost_chosen(n=64)
        print("one position signs two messages, the second picked by the attacker among 4,096:")
        print(f"  forging costs 2^{c5:.1f} hash trials at 64 bytes, 2^{c2:.1f} at 32 bytes (median)")
        return
    print("Generic search (log2 work; quantum figures are Grover iterations)")
    print(f"  {'':68} {'512-bit':>15} {'256-bit':>15}")
    for (what, c5, q5), (_, c2, q2) in zip(generic(512), generic(256)):
        print(f"  {what:68} {c5:7.0f} /{q5:6.1f} {c2:7.0f} /{q2:6.1f}")
    print("  classical / quantum. The collision and many-signature quantum figures need quantum")
    print("  memory as large as the search and are theoretical.")
    print()
    print("One position signs several random messages (median log2 hash trials to forge)")
    print(f"  {'':68} {'512-bit':>15} {'256-bit':>15}")
    for t, c5, c2 in reuse():
        print(f"  {str(t) + ' messages at one position':68} {c5:15.1f} {c2:15.1f}")
    print("  lower still when the attacker picks a message: python3 bounds256.py --chosen")
    print()
    print("Where the assumed sum reaches one (log2 quantum queries)")
    print(f"  {'':68} {'512-bit':>15} {'256-bit':>15}")
    for (what, f5), (_, f2) in zip(floors(512), floors(256)):
        print(f"  {what:68} {f5:15.1f} {f2:15.1f}")
    print("  one term per XMSS key is added, so the figure falls as keys are added. This is")
    print("  a heuristic with unsupported terms (see BOUNDS.md). Scale: an AES-256 key search is 128.")


if __name__ == "__main__":
    main()
