"""Capacity rule and worked examples for DEFAULTS.md. No change to signing policy."""

from typing import NamedTuple

from cylor import decode_profile

# In order of increasing detached signature size among the six candidates.
CANDIDATES = (0x01, 0x11, 0x12, 0x21, 0x22, 0x23)
MARGIN_PERCENT = 25


class Example(NamedTuple):
    workload: str
    per_day: int
    years: int
    expected: int

    @property
    def demand(self):
        return self.per_day * 365 * self.years


EXAMPLES = (
    Example("Small", 2, 1, 0x01),
    Example("General", 100, 10, 0x11),
    Example("Long-lived", 250, 30, 0x12),
    Example("Shared", 10_000, 10, 0x21),
    Example("High volume", 300_000, 10, 0x22),
    Example("High volume, long life", 1_000_000, 20, 0x23),
)


def required_positions(profile, demand, margin_percent=MARGIN_PERCENT):
    """Integer demand plus a rounded-up margin and one lost root child, if any."""
    depth, width, *_ = decode_profile(profile)
    lost = width ** (depth - 1) if depth > 1 else 0
    return demand + (demand * margin_percent + 99) // 100 + lost


def recommend(demand, margin_percent=MARGIN_PERCENT, *, eligible=CANDIDATES):
    """First default that fits, after the caller filters for resource limits."""
    if type(demand) is not int or demand <= 0 or type(margin_percent) is not int or margin_percent < 0:
        raise ValueError("expected positive integer demand and nonnegative integer margin percent")
    allowed = set(eligible)
    for profile in CANDIDATES:
        depth, width, *_ = decode_profile(profile)
        if profile in allowed and required_positions(profile, demand, margin_percent) <= width ** depth:
            return profile
    return None
