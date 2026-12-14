"""Counts for the v3 assessment. See BOUNDS.md for the interruption schedule."""

from dataclasses import dataclass

from cylor import decode_profile
from profile_defaults import EXAMPLES, required_positions


@dataclass(frozen=True)
class Exposure:
    """Totals over roots with identical workloads, including lost calls."""

    profile: int
    roots: int
    completed: int
    retries: int
    burns: int
    lost_positions: int
    slots: tuple[int, ...]  # descriptors at each level, root first
    keys: int               # all blocks, even those with no signing requests
    used_keys: int          # blocks reached by at least one charged invocation

    @property
    def certificates(self):
        return sum(self.slots[1:])

    @property
    def calls(self):
        return self.completed + self.burns + self.certificates

    @property
    def positions(self):
        return self.completed + self.burns + self.lost_positions

    @property
    def expansions(self):
        # One instance per root, one tail per descriptor, three seeds per block.
        return self.roots + sum(self.slots) + 3 * self.keys


def count(profile, completed, *, burns=0, lost_children=0, retries=0, roots=1):
    """Per root, lose whole root children, then pack all bottom reservations.
    Charge interruptions after invocation. Exact retries read committed rows.
    """
    counts = (profile, completed, burns, lost_children, retries, roots)
    if any(type(x) is not int or x < 0 for x in counts) or profile > 255 or not roots:
        raise ValueError("expected a profile byte, nonnegative counts and positive roots")
    d, b, _, s, g = decode_profile(profile)
    if (d == 1 and lost_children) or (not completed and retries):
        raise ValueError("no child to lose or no committed row to retry")
    lost = lost_children * b ** (d - 1)
    bottom = completed + burns
    if bottom + lost > b ** d:
        raise ValueError("workload exceeds root capacity")

    # One parent call for each child descriptor. A lost child has no descendants.
    children = [-(-bottom // b ** k) for k in range(d - 1, 0, -1)]
    if children:
        children[0] += lost_children
    slots = tuple(roots * n for n in [1, *children])
    # Slot and block boundaries align. Only the last block at each level may
    # be partial, with at most min(s,b) usable positions per block.
    used = sum(-(-calls // min(s, b)) for calls in [*children, bottom])
    return Exposure(profile, roots, roots * completed, roots * retries, roots * burns, roots * lost,
                    slots, g * sum(slots), roots * used)


def examples():
    """Allocate the whole defaults margin to burns, and retry every commit once."""
    for case in EXAMPLES:
        p = case.expected
        if p in (0x11, 0x22):
            n = case.demand
            margin = required_positions(p, n) - required_positions(p, n, 0)
            yield p, count(p, n, burns=margin, lost_children=1, retries=n)
