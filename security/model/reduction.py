"""Resource and probability accounting for REDUCTION.md and XMSS-BOUND.md."""

from fractions import Fraction

from cylor import LEN, W, XMSS_OID, decode_profile
from exposure import Exposure

N = 1 << 512


def _budgets(*counts):
    if any(type(x) is not int or x < 0 for x in counts):
        raise ValueError("expected nonnegative integer budgets")


def xmss_costs(h):
    """Whole SHA-512 calls for cached construction, signing and verification."""
    chains = LEN * 3 * (W - 1)
    ltree = 4 * (LEN - 1)
    leaves = 1 << h
    build = leaves * (LEN + chains + ltree) + 4 * (leaves - 1)
    return build, 2 + LEN + chains, 1 + chains + ltree + 4 * h


def overhead(x: Exposure, *, verifications, records, history):
    """Extra SHA-512 and SHA3-512 calls in ONE reduction, including a padded target."""
    _budgets(verifications, records, history)
    d, b, h, s, _ = decode_profile(x.profile)
    build, sign, verify = xmss_costs(h)
    extra2 = (2 * (x.roots + x.expansions) + x.keys * build + (x.calls + min(s, b)) * sign
              + (d * (verifications + records) + 1) * verify)
    extra3 = b * sum(x.slots) + x.roots + (d * b + 1) * verifications + history
    return extra2, extra3


def ideal_kdf(q2, expansions):
    """One root, one public random function for all SHA-512 uses. Classical, quantum."""
    _budgets(q2, expansions)
    pairs = expansions * (expansions - 1) // 2
    return (min(Fraction(1), Fraction(2 * q2 + pairs, N)),
            min(Fraction(1), Fraction(8 * q2, 1 << 256) + Fraction(pairs, N)))


def ideal_collisions(q):
    """An observed pair in q calls. Birthday union and Chung et al. Thm 5.29."""
    _budgets(q)
    return (min(Fraction(1), Fraction(q * (q - 1) // 2, N)),
            min(Fraction(1), Fraction(400 * (q + 1)**3, N)))


def xmss_queries(q2, h, u):
    """Public allowance plus a full challenger, including its final verification."""
    _budgets(q2, h, u)
    if h not in XMSS_OID or u > 1 << h:
        raise ValueError("expected a v3 height and at most one signing query per leaf")
    build, sign, verify = xmss_costs(h)
    return q2 + build + u * sign + verify


def ideal_xmss(q2, h, u):
    """One shared random function. Return classical and quantum one-key ceilings."""
    q = xmss_queries(q2, h, u)
    targets = (1 << h) * LEN * (W - 1)
    classical, quantum = ideal_collisions(q)
    return (min(Fraction(1), classical + Fraction(targets * (q + 1), N)),
            min(Fraction(1), quantum + Fraction(targets * (2 * q + 1)**2, N)))


def _weighted_sum(*terms):
    if any(v is None for _, v in terms):
        return None
    if any(type(v) not in (int, Fraction) or not 0 <= v <= 1 for _, v in terms):
        raise ValueError("expected exact probability bounds")
    return min(Fraction(1), sum(count * v for count, v in terms))


def combine(x: Exposure, *, extract=None, expand=None, xmss=None):
    """One adversary class, per-root KDF and per-block XMSS hypotheses at full budgets."""
    return _weighted_sum((x.roots, extract), (x.roots, expand), (x.keys, xmss))


def combine_joint(x: Exposure, *, kdf=None, xmss=None):
    """Identical roots, with one joint seed replacement bound per root."""
    return _weighted_sum((x.roots, kdf), (x.keys, xmss))
