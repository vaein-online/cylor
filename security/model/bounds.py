"""Security numbers for Cylor v3.

    python3 bounds.py                 # tables for the example profiles
    python3 bounds.py 0x22 40         # one profile byte, log2(messages signed)
    python3 bounds.py --chosen        # reuse of a position when the attacker picks a message (30 s)

The history and signature bounds use ideal random functions.
The search scenarios and XMSS sensitivity calculation are estimates.
See ../BOUNDS.md for the exact games, sources and missing hypotheses.
"""
import math
import os
import random
import statistics
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

from bench_tables import table
from cylor import decode_profile, sizes
from exposure import count, examples
from reduction import combine_joint, ideal_collisions, ideal_kdf, ideal_xmss, overhead, xmss_queries

N_BITS = 512                     # digest size of every hash in the scheme
H = 2.0 ** N_BITS                # number of digests
SQRT_H = 2.0 ** (N_BITS // 2)
HISTORY_RANGE = 1 << 512          # revision 2, independent of the signature estimates
W = 16                           # Winternitz base


# ------------------------------------------------------------ attack scenarios --
def attacks():
    """(what, classical, quantum, note)"""
    n = N_BITS
    return [
        ("one target: second preimage of a chain value, tree node or message digest",
         n, n / 2, "Grover search in the unstructured model"),
        ("one target: recover a seed from public values",
         n, n / 2, "Grover search over a 512-bit key"),
        ("a signed message of 2^13 blocks (1 MiB): long-message second preimage",
         n - 13 + 1, (n - 13) / 2, "quantum figure is an estimate and needs 2^13 quantum memory"),
        ("2^33 signatures seen: a digest matching any one of them",
         n - 33, (n - 33) / 2, "assumes pooling and 2^33 quantum memory"),
        ("2^64 signatures seen: a digest matching any one of them",
         n - 64, (n - 64) / 2, "assumes pooling and 2^64 quantum memory"),
        ("2^40 roots in use: recover the seed of any one of them",
         n - 40, (n - 40) / 2, "assumes pooling and 2^40 quantum memory"),
    ]


# --------------------------------------------- random-function history games --
def _probability(numerator):
    return Fraction(min(numerator, HISTORY_RANGE), HISTORY_RANGE)


def chosen_openings(q):
    """Classical birthday union and Chung et al. Thm 5.29, including replay."""
    return ideal_collisions(q)


def fixed_opening(q, frames):
    """Only for a fresh oracle outside the revealed honest transcript.
    Count prior collisions and charge two predicate queries per quantum call
    in Drake et al. Lemma 11. See BOUNDS.md for the reduction.
    """
    if type(q) is not int or q < 0 or type(frames) is not int or frames <= 0:
        raise ValueError("expected a query budget and a positive honest frame count")
    prior = frames * (frames - 1) // 2
    return (_probability(prior + frames * (q + 1)),
            _probability(prior + 8 * frames * (2 * q + 1)**2))


def power_ceiling(p):
    """Round a dyadic probability UP to a power of two, using integers."""
    if p.denominator & (p.denominator - 1):
        raise ValueError("expected a dyadic probability")
    if p == 0:
        return "0"
    exponent = (p.numerator - 1).bit_length() - (p.denominator.bit_length() - 1)
    return f"2^{exponent}"


# ----------------------------------------- historical XMSS heuristic only --
def usage(profile, log2_sigs):
    """Uninterrupted, one root. Used also by the candidate comparison."""
    d, b, _, s, _ = decode_profile(profile)
    n = min(1 << log2_sigs, b ** d)
    x = count(profile, n)
    return n, sum(x.slots), x.keys, min(s, b)


def message_estimate(q, qs, *, indexed):
    """Grilo et al. §3.2. Only the indexed variant uses the final display."""
    targets = 1 if indexed else qs
    return 8 * targets * (qs + q)**2 / H + 1.5 * qs * math.sqrt((q + qs) / H)


def xmss_estimate(q, qs, *, indexed):
    """Sensitivity calculation only. The games and query budgets do not compose."""
    ud = (W - 2) * 12 * q / SQRT_H                               # (w-2) x SM-UD      [D25 Thm 4]
    pre = 8 * (q + 1) ** 2 / H + 12 * (q + 1) / SQRT_H            # SM-PRE             [D25 Thm 7]
    tcr = 3 * (32 * (q + 1) ** 2 / H + 32 * q ** 2 / H)           # SM-TCR: F, L-tree, tree
    prf = 2 * 8 * (q + 1) ** 2 / H     # two PRFs; order (q+1)^2/2^n, the constant 8 is assumed
    return ud + pre + tcr + prf + message_estimate(q, qs, indexed=indexed)


def crossing(keys, qs, log2_p=0.0, *, indexed=False):
    """Log2 quantum queries where the assumed sum reaches 2^log2_p.
    Retain the historical HKDF placeholder even for the one-key comparison.
    """
    lo, hi = 0.0, N_BITS / 2
    for _ in range(80):
        mid = (lo + hi) / 2
        q = 2.0 ** mid
        assumed_kdf = 8 * (q + 1)**2 / H
        if assumed_kdf + keys * xmss_estimate(q, qs, indexed=indexed) < 2.0 ** log2_p:
            lo = mid
        else:
            hi = mid
    return lo


# ----------------------------------------------- a position signs twice --
def _digits(rnd, n):
    d = [rnd.randrange(W) for _ in range(n)]
    c = sum(W - 1 - x for x in d)
    return d + [(c >> 8) & 15, (c >> 4) & 15, c & 15]


def forge_cost(sigs, n):
    """log2 of hash trials to forge, given the digit strings one leaf has signed.

    The forger may take, on each WOTS+ chain, the lowest value any signature revealed and
    hash forward from it. A fresh digest works when each of its n digits and each of its 3
    checksum digits is at least that lowest digit. Exact probability, no sampling.
    """
    low = [min(col) for col in zip(*sigs)]
    logp = sum(math.log2((W - m) / W) for m in low[:n])
    dist = [1.0]                      # distribution of the forger's checksum
    for m in low[:n]:
        k = W - 1 - m
        pre = [0.0]
        for v in dist:
            pre.append(pre[-1] + v)
        size = len(dist)
        dist = [(pre[min(j, size - 1) + 1] - pre[max(j - k, 0)]) / (k + 1)
                for j in range(size + k)]
    good = sum(pr for c, pr in enumerate(dist)
               if (c >> 8) & 15 >= low[n] and (c >> 4) & 15 >= low[n + 1] and c & 15 >= low[n + 2])
    return -(logp + math.log2(good)) if good > 0 else float("inf")


def reuse_cost(times, n=128, trials=200, seed=1):
    """Median forging cost after one leaf signed `times` random messages. n = 128 digits is
    this scheme, n = 64 is XMSS with 32-byte digests."""
    rnd = random.Random(seed)
    return statistics.median(forge_cost([_digits(rnd, n) for _ in range(times)], n)
                             for _ in range(trials))


def _best_second(args):
    seed, n, candidates = args
    rnd = random.Random(seed)
    first = _digits(rnd, n)
    return min(forge_cost([first, _digits(rnd, n)], n) for _ in range(candidates))


def reuse_cost_chosen(candidates=4096, n=128, firsts=20):
    """Same, two messages, when the attacker picks the second among `candidates`. After the
    first signature everything that enters the digest is public, so candidates can be
    compared offline before one is offered for signing."""
    with ProcessPoolExecutor(os.cpu_count()) as pool:
        return statistics.median(pool.map(_best_second, [(s, n, candidates) for s in range(firsts)]))


# ------------------------------------------------------------------ output --
def assessment():
    """Reproducible tables in BOUNDS.md. No probability model for the real hashes."""
    q = 1 << 128
    counts, exposure = [], []
    games = [["Two chosen", "—", *map(power_ceiling, chosen_openings(q))]]
    estimates = []

    def compare(name, keys, qs):
        estimates.append([name, f"{keys:,}", qs,
                          *(f"{crossing(keys, qs, target, indexed=i):.2f}"
                            for target in (0, -30) for i in (False, True))])

    compare("Single block", 1, 1024)
    for p, x in examples():
        name = f"0x{p:02x}"
        counts.append([name, x.roots, f"{x.completed:,}", f"{x.retries:,}", f"{x.burns:,}",
                       f"{x.lost_positions:,}", f"{x.positions:,}"])
        exposure.append([name, " / ".join(f"{v:,}" for v in x.slots), f"{x.certificates:,}",
                         f"{x.calls:,}", f"{x.keys:,}", f"{x.used_keys:,}", f"{x.expansions:,}"])
        frames = 2 * x.completed
        games.append([f"Fixed {name}", f"{frames:,}", *map(power_ceiling, fixed_opening(q, frames))])
        compare(name, x.keys, decode_profile(p)[3])

    for p, log in [(0x22, 20), (0x22, 33), (0xff, 64)]:
        _, _, keys, qs = usage(p, log)
        compare(f"0x{p:02x} 2^{log}", keys, qs)

    return "\n\n".join([
        "Cylor v3 and revision 2, classical and quantum (see BOUNDS.md)",
        "Pr[accepted without exact call] <= Pr[located XMSS forgery]. Concrete probability unknown.\n"
        "Pr[disagreement below record] <= Pr[violation] + Pr[located forgery] + Pr[step collision]. "
        "Concrete probability unknown.\n"
        "SHA3-512 binding, chosen or fixed opening. Concrete probability unknown.",
        "Workload assumptions and counts",
        table(["Profile", "Roots", "New", "Retries", "Burns", "Subtree loss", "Positions"], counts),
        table(["Profile", "Slots by level", "Certificates", "XMSS calls", "All keys", "Used keys",
               "Expansions"], exposure),
        "Random function only, success probability ceilings at 2^128 queries",
        table(["Opening", "Honest frames", "Classical", "Quantum"], games),
        "XMSS heuristic only, log2 quantum queries where the assumed sum reaches 1 or 2^-30",
        table(["Case", "Keys", "Per key", "Old 1", "Indexed 1", "Old 2^-30", "Indexed 2^-30"],
              estimates),
    ])


def reduction_tables():
    """Per-reduction allowances, with 2^128 outside queries to each public hash."""
    resources, terms, signatures = [], [], []
    outside = 1 << 128
    for p, x in examples():
        _, b, h, s, _ = decode_profile(p)
        attempts = x.completed + x.burns
        records = x.completed + x.retries + x.roots
        verifications = attempts + records
        history = 4 * (verifications + x.retries + x.roots)
        extra2, extra3 = overhead(x, verifications=verifications, records=records,
                                  history=history)
        e = x.expansions // x.roots
        name = f"0x{p:02x}"
        resources.append([name, *(f"{v:,}" for v in (records, verifications, history, extra2, extra3))])
        q2, u = outside + extra2, min(s, b)
        kdf = ideal_kdf(q2, e)
        terms.append([name, x.roots, f"{e:,}", f"{x.keys:,}", h, f"{u:,}",
                      *map(power_ceiling, kdf)])
        q = xmss_queries(q2, h, u)
        for kind, joint, key in zip(("Classical", "Quantum"), kdf, ideal_xmss(q2, h, u)):
            total = combine_joint(x, kdf=joint, xmss=key)
            signatures.append([name, kind, f"{q - outside:,}", power_ceiling(joint),
                               power_ceiling(key), power_ceiling(total)])
    return "\n\n".join([
        "Conditional reduction (see REDUCTION.md). Concrete KDF and XMSS terms unknown.",
        table(["Profile", "Records", "Verifications", "History", "Extra SHA-512", "Extra SHA3-512"],
              resources),
        "Last two columns bound seed replacement per root for ideal SHA-512 only.",
        table(["Profile", "Roots", "E per root", "Blocks", "h", "u", "KDF classical", "KDF quantum"],
              terms),
        "One shared random function for SHA-512 only (see XMSS-BOUND.md). "
        "At most 2^128 outside queries per hash.",
        table(["Profile", "Class", "q minus 2^128", "KDF per root", "XMSS per key", "Located forgery"],
              signatures),
    ])


def main():
    args = sys.argv[1:]
    if args[:1] == ["--chosen"]:
        c = reuse_cost_chosen()
        print("one position signs two messages, the second chosen by the attacker among 4,096:")
        print(f"  estimated work 2^{c:.1f} classical, 2^{c / 2:.1f} quantum (median)")
        return

    print(assessment())
    print(reduction_tables())
    if args:
        p = int(args[0], 16)
        n, _, keys, qs = usage(p, int(args[1]) if len(args) > 1 else 40)
        pk, sig, _, _ = sizes(p)
        print(f"  0x{p:02x}, key {pk:,} B, signature {sig:,} B, {n:,} uninterrupted calls, "
              f"{keys:,} block keys, old heuristic crossings "
              f"{crossing(keys, qs):.2f} and {crossing(keys, qs, -30):.2f}")
    print()
    print("Generic attack scenarios (estimated log2 hash evaluations / Grover iterations)")
    print(f"  {'situation':76} {'classical':>9} {'quantum':>8}")
    for what, c, qn, note in attacks():
        print(f"  {what:76} {c:9.1f} {qn:8.1f}")
        print(f"      {note}")
    print("  Pooling and memory assumptions are scenario-specific. No security level follows.")
    print()
    print("Position reuse scenario (estimated median log2 work)")
    print(f"  {'messages at one position':28} {'classical':>9} {'quantum':>8}   "
          f"{'with 32-byte digests':>22}")
    print(f"  {'1  (the rule is kept)':28} {512.0:9.1f} {256.0:8.1f}   {256.0:13.1f} {128.0:8.1f}")
    for t in (2, 3, 4, 8):
        c, c32 = reuse_cost(t), reuse_cost(t, 64)
        print(f"  {t:<28} {c:9.1f} {c / 2:8.1f}   {c32:13.1f} {c32 / 2:8.1f}")
    print("  lower still when the attacker picks a message: python3 bounds.py --chosen")


if __name__ == "__main__":
    main()
