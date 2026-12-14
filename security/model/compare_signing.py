"""Compare the checkpoint signer with the original Lean binary and Python.

Build both checkSigning binaries as shown in SIGNER.md. Only use the public
test seed. No address selection, including at the two rollovers.
"""
from pathlib import Path
import sys
import unittest

import cylor
from test_signing import Bench, EXE


def compare(case, previous, profile):
    current = Bench(case, profile)
    original = Bench(case, profile, exe=previous)
    both = current, original
    width = current.model.params[1]
    signed = 0

    def restart():
        for bench in both:
            bench.crash()
            bench.open(cold=True)
        case.assertEqual(current.stored(), original.stored())

    def signature(address, calls, links):
        nonlocal signed
        doc = cylor.U32(signed)
        # Check every byte against Python, and verify at this address.
        new = current.signature(address, calls, message=doc)
        current.links(links)
        count, (kind, raw) = original.sign(address, message=doc)
        case.assertEqual((count, kind), (calls, "signature"))
        case.assertEqual(bytes.fromhex(raw), new.raw)
        if calls > 1:
            case.assertEqual(current.stored(), original.stored())
        signed += 1

    for bench in both:
        bench.open()
    path = (0, 0) if profile == 0x20 else ()
    for i in range(width):
        if i == 32:       # first position after releasing z[32]
            restart()
        calls = len(path) + 1 if i == 0 else 1
        built = calls if i == 0 else int(i == 32)
        signature((*path, i), calls, built * width + (calls - 1) * 31 + (width - 1 - i) % 32)
    if not path:
        for bench in both:
            case.assertEqual(bench.sign(), (0, "exhausted"))
    else:
        # Cold restart at 32 left only the bottom slot. The first rollover
        # rebuilds the parent as well as opening the new child.
        signature((0, 1, 0), 2, 2 * width + 30 + 31)
        for bench in both:
            bench.skip(511)
            bench.skip(509)
        signature((0, 511, 0), 2, width + 31)
        for bench in both:
            bench.skip(510)
        signature((0, 511, 511), 1, 0)
        signature((1, 0, 0), 3, 3 * width + 30 + 31 + 31)
    case.assertEqual(current.stored(), original.stored())
    print(f"0x{profile:02x}  {signed} identical signatures, link counts and stored state checked", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2 or Path(sys.argv[1]).samefile(EXE):
        sys.exit("usage: python3 -B compare_signing.py PATH_TO_PREVIOUS_CHECKSIGNING")
    for code in (0x02, 0x20):
        case = unittest.TestCase()
        try:
            compare(case, Path(sys.argv[1]).resolve(), code)
        finally:
            case.doCleanups()
