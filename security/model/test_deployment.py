"""Tabletop decisions for DEPLOYMENT.md. No connections, keys or supervisor commands."""
from dataclasses import dataclass, replace
from enum import Enum, auto
from itertools import product
from pathlib import Path
import unittest

from cylor import U32, sizes
from history import History
from profile_defaults import required_positions


class Check(Enum):
    CURRENT = auto()
    MISSING = auto()
    EXPIRED = auto()
    CONTRADICTED = auto()


class Tip(Enum):
    CLOSED = auto()       # authenticated latest END, no gaps or later dispatch
    UNAVAILABLE = auto()
    STALE = auto()
    DISPUTED = auto()
    OPEN = auto()         # confirmed unmatched BEGIN after resolving all writes
    LOST = auto()         # no surviving independent record


class Root(Enum):
    CLEARED = auto()
    UNKNOWN = auto()
    STORAGE_LOST = auto()  # original primary or signer directory permanently lost
    COMPROMISED = auto()
    RETIRED = auto()


@dataclass(frozen=True)
class Snapshot:
    """Symbols stand for the compared contents of whole groups of rows."""
    generation: int
    version: int
    branch: str
    publications: str
    readers: str


@dataclass(frozen=True)
class Attempt:
    root: Root
    signer: Check
    primary: Check
    identity: Check
    lineage: Check
    tip: Tip
    last_end: Snapshot | None
    database: Snapshot | None
    mark: tuple[int, int] | None

    def latest(self):
        return (self.lineage is Check.CURRENT and self.tip is Tip.CLOSED
                and self.last_end is not None and self.database == self.last_end
                and self.mark == (self.last_end.generation, self.last_end.version))

    def decision(self):
        if (self.root in (Root.STORAGE_LOST, Root.COMPROMISED, Root.RETIRED)
                or self.tip in (Tip.OPEN, Tip.LOST)):
            return "RETIRE"
        if (self.root is Root.CLEARED and self.signer is Check.CURRENT
                and self.primary is Check.CURRENT and self.identity is Check.CURRENT
                and self.latest()):
            return "RECOVER"
        return "STOP"


# First batch, generation zero. No local observation changes when the only
# surviving database is a backup taken just before an unmarked burn.
BATCH = Snapshot(0, 16, "1/4, original certificate", "0..2", "prefixes 3/1, gap [1,2)")
READY = Attempt(Root.CLEARED, Check.CURRENT, Check.CURRENT, Check.CURRENT,
                Check.CURRENT, Tip.CLOSED, BATCH, BATCH, (0, 16))


def examples():
    yield "Original storage after WAL replay, all checks current", READY
    yield "Missing signer-fenced", replace(READY, signer=Check.MISSING)
    yield "Missing primary-exclusive", replace(READY, primary=Check.MISSING)
    yield "Missing identity-matches", replace(READY, identity=Check.MISSING)
    yield "Missing latest because W is unavailable", replace(READY, tip=Tip.UNAVAILABLE)
    yield "Worker paused after the final ownership check", replace(READY, signer=Check.CONTRADICTED)
    yield "Old primary may restart", replace(READY, primary=Check.CONTRADICTED)
    yield "Full pin differs from the trustee's", replace(READY, identity=Check.CONTRADICTED)
    yield "Retirement register unavailable", replace(READY, root=Root.UNKNOWN)
    yield "Cached journal tip from a previous attempt", replace(READY, tip=Tip.STALE)
    backup = replace(READY, lineage=Check.CONTRADICTED)
    yield "Restored backup, even with identical rows", backup
    gap = replace(BATCH, readers="prefixes 3/1, gap absent")
    yield "Matching mark and version but reader gap missing", replace(READY, database=gap)
    cert = replace(BATCH, branch="1/4, changed certificate")
    yield "Matching mark and version but certificate changed", replace(READY, database=cert)
    yield "Matching mark on a backup missing a burn, final BEGIN confirmed open", replace(
        backup, tip=Tip.OPEN)
    yield "Original primary intact but final BEGIN confirmed open", replace(READY, tip=Tip.OPEN)
    yield "Only a backup survives, even though it matches W", replace(backup, root=Root.STORAGE_LOST)
    yield "Signer directory permanently lost", replace(READY, root=Root.STORAGE_LOST, mark=None)
    yield "Independent record permanently lost", replace(READY, tip=Tip.LOST, last_end=None)
    yield "Seed copy outside custody", replace(READY, root=Root.COMPROMISED)
    yield "Reopen after retirement, local retirement flag rolled back", replace(
        READY, root=Root.RETIRED)


class Deployment(unittest.TestCase):
    def test_published_decisions(self):
        guide = (Path(__file__).resolve().parents[1] / "DEPLOYMENT.md").read_text()
        table = guide.split("| Observation | Decision |\n|---|---|\n")[1].split("\n\n")[0]
        decisions = [f"| {name} | {case.decision()} |" for name, case in examples()]
        self.maxDiff = None
        self.assertEqual(decisions, table.splitlines())

    def test_only_one_combination_allows_recovery(self):
        # Even identical local rows and mark cannot compensate for unknown freshness.
        for root, signer, primary, identity, lineage, tip in product(
                Root, Check, Check, Check, Check, Tip):
            case = replace(READY, root=root, signer=signer, primary=primary,
                           identity=identity, lineage=lineage, tip=tip)
            self.assertEqual(case.decision() == "RECOVER", case == READY, case)
            if root is Root.RETIRED:
                self.assertEqual(case.decision(), "RETIRE", case)

    def test_boundary(self):
        for image in (None, replace(BATCH, generation=1), replace(BATCH, version=15),
                      replace(BATCH, publications="0..1"), replace(BATCH, readers="reader 2 lost"),
                      replace(BATCH, branch="1/3, original certificate")):
            self.assertEqual(replace(READY, database=image).decision(), "STOP")
            self.assertEqual(replace(READY, last_end=image).decision(), "STOP")
        self.assertEqual(replace(READY, database=None, last_end=None).decision(), "STOP")
        for mark in (None, (0, 15), (0, 17), (1, 16)):
            self.assertEqual(replace(READY, mark=mark).decision(), "STOP")

    def test_workload(self):
        profile = 0x11
        key_size = sizes(profile)[0]
        history = History(U32(3) + bytes([profile]) + bytes(key_size - 5), b"pilot")
        self.assertEqual(key_size, 265)
        daily = 10 * (1 + 3)
        needed = required_positions(profile, 30 * daily)
        self.assertEqual((needed, history.capacity - needed), (2524, 1046052))
        self.assertEqual(required_positions(profile, 3 * daily), 1174)
        record = 32 + history.package_size + 64 + 2 * 48
        count = 30 * 10 * 3
        charges = (count * record, (count - 1) * record + 2 * 48)
        self.assertEqual(charges, (16938900, 16920175))
        self.assertLess(max(charges), 33554432)


if __name__ == "__main__":
    unittest.main()
