"""Compare the Lean allocator to a Cartesian product of §9 completion traces.

The Python oracle enumerates choices for each position independently. It
has no counters, cursor, owner, rollover code or calls into the Lean planner.
A path starts at R. Each S commits and each X crashes before commit.
"""

from itertools import chain, product
from pathlib import Path
import subprocess


def completions(shape, slot=()):
    """A position either burns or succeeds with any complete child history."""
    if not shape:
        yield ()
        return
    choices = []
    for i in range(shape[0]):
        address = slot + (i,)
        burned = ((address, "X"),)
        accepted = ((address, "S"),)
        choices.append([burned] + [
            accepted + child for child in completions(shape[1:], address)
        ])
    for parts in product(*choices):
        yield tuple(chain.from_iterable(parts))


def expected_tree():
    tree = {}
    count = 0
    for trace in completions((2, 2, 3)):
        path = "R"
        for address, outcome in trace:
            value = ".".join(map(str, address))
            if tree.setdefault(path, value) != value:
                raise ValueError(f"inconsistent oracle at {path}")
            path += outcome
        if path in tree:
            raise ValueError(f"repeated or premature terminal at {path}")
        tree[path] = "-"
        count += 1
    if count != 6724:
        raise ValueError(f"expected 6724 toy completions, got {count}")
    return tree


def compare(lines):
    expected = expected_tree()
    seen = set()
    for line in lines:
        path, value = line.split()
        if path in seen:
            raise ValueError(f"repeated trace {path}")
        if expected.get(path) != value:
            raise ValueError(f"trace {path}: expected {expected.get(path)}, got {value}")
        seen.add(path)
    for path in expected:
        if path not in seen:
            raise ValueError(f"missing trace {path}, expected {expected[path]}")
    return len(seen)


def test_allocator():
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "CheckAllocator.lean"],
        cwd=Path(__file__).parent / "lean", text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode:
        # Keep Lean's diagnostic and the decisions leading up to the error.
        raise SystemExit(result.stdout[-3000:])
    lines = result.stdout.splitlines()
    count = compare(lines)
    for invalid, diagnostic in [
        (["R 1"], "trace R: expected 0, got 1"),
        (lines + ["R 0"], "repeated trace R"),
        ([line for line in lines if line != "RXX -"], "missing trace RXX"),
    ]:
        try:
            compare(invalid)
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError(f"missed {diagnostic}")
    print(f"PASS  allocator: {count:,} prefixes including 6,724 complete toy traces")
    print("PASS  stale ownership at the block boundary and recovery after the last U384 address")


if __name__ == "__main__":
    test_allocator()
