"""Compare Lean's checked codecs to the independent Python model before hashing."""

from pathlib import Path
import subprocess
from unittest.mock import patch

import cylor
import history


ROOT = bytes(range(64))
APP = b"A\x00\x80\xff\x00"
BEFORE = bytes(255 - i for i in range(64))
DIGEST = bytes(17 * i % 256 for i in range(64))
DOCUMENT = bytes(range(256)) + b"\x00"

DIMENSIONS = (
    "profile", "depth", "width", "height", "leaves", "keys", "capacity",
    "public key", "signature", "descriptor", "XMSS", "address", "package", "skip",
)
FIELDS = {
    "context": ("application", "index", "commitment"),
    "document": ("root", "context", "document"),
    "step": ("root", "address", "context", "digest"),
}


def field_at(frame, expected, offset):
    """Locate a byte using trusted Python lengths, even if Lean's lengths differ."""
    start = 0
    for name in ("marker", "label", "count", *FIELDS[frame]):
        if name == "count":
            if offset < start + 4:
                return name
            start += 4
            continue
        size = int.from_bytes(expected[start:start+8], "big")
        start += 8
        if offset < start:
            return name + " length"
        if offset < start + size:
            if name == "context":
                nested = field_at(name, expected[start:start+size], offset - start)
                return "context." + nested
            return name
        start += size
    return "trailing bytes"


def compare_frame(tag, name, expected, actual):
    if expected == actual:
        return
    offset = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                  min(len(expected), len(actual)))
    field = field_at(name, expected, offset)
    want = expected[offset:offset+1].hex() or "end"
    got = actual[offset:offset+1].hex() or "end"
    raise ValueError(f"{tag} {name}.{field} at byte {offset}: Python {want}, Lean {got}")


def row(rows, tag, kind, size):
    parts = next(rows, "").split()
    if len(parts) != size + 1 or parts[0] != kind:
        raise ValueError(f"{tag}: expected {kind} with {size} values, got {parts[:3]}")
    return parts[1:]


def frames(h, k):
    address = tuple(k // h.width**j % h.width for j in reversed(range(h.depth)))
    x = h.context(k, BEFORE)
    # Capture the exact hash inputs of the existing methods. The supplied
    # step digest deliberately does not depend on the document frame.
    with patch.object(history, "H", lambda data: data):
        return x, h.digest(x, DOCUMENT), h.step(cylor.path(address), x, DIGEST)


def compare(lines):
    rows = iter(lines)
    for width, encode in [(1, cylor.U8), (4, cylor.U32), (8, cylor.U64), (48, history.index)]:
        limit = 256 ** width
        for n in (0, 1, 127, limit // 2, limit - 1):
            tag = f"U{width*8} {n}"
            w, value, hex_bytes = row(rows, tag, "I", 3)
            if (int(w), int(value), bytes.fromhex(hex_bytes)) != (width, n, encode(n)):
                raise ValueError(f"{tag}: wrong integer encoding {hex_bytes}")

    comparisons = 0
    for code in range(256):
        tag = f"profile 0x{code:02X}"
        key, sig, desc, xmss = cylor.sizes(code)
        # Only the profile and lengths matter. No real key or digest is needed.
        pk = cylor.U32(3) + cylor.U8(code) + bytes(key - 5)
        with patch.object(history, "H", lambda _: ROOT):
            h = history.History(pk, APP)
        dims = (code, *cylor.decode_profile(code), h.capacity, key, sig, desc, xmss,
                len(cylor.path([0] * h.depth)), h.package_size, h.skip_size)
        actual = row(rows, tag, "D", len(DIMENSIONS))
        for field, want, got in zip(DIMENSIONS, dims, actual, strict=True):
            if want != int(got):
                raise ValueError(f"{tag} {field}: Python {want}, Lean {got}")

        for k in (0, h.capacity // 2, h.capacity - 1):
            case = f"{tag} index {k}"
            p, index, *wire = row(rows, case, "V", 5)
            if (int(p), int(index)) != (code, k):
                raise ValueError(f"{case}: unexpected vector for profile {p} index {index}")
            for name, expected, got in zip(FIELDS, frames(h, k), wire, strict=True):
                compare_frame(case, name, expected, bytes.fromhex(got))
                comparisons += 1
    if next(rows, None) is not None or comparisons != 2304:
        raise ValueError(f"unexpected vector count after {comparisons} comparisons")


def test_wire():
    project = Path(__file__).resolve().parents[1] / "lean"
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "CheckWire.lean"],
        cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout[-3000:])
    lines = result.stdout.splitlines()
    compare(lines)

    # Damage the first profile and case to exercise the diagnostics themselves.
    i = next(j for j, line in enumerate(lines) if line.startswith("D 0 "))
    dims = lines[i].split()
    dims[DIMENSIONS.index("width") + 1] = "513"
    vector = lines[i+1].split()
    vector[4] = vector[4].replace(APP.hex(), "420080ff00", 1)
    for invalid, diagnostic in [
        (lines[:i] + [" ".join(dims)], "profile 0x00 width:"),
        (lines[:i+1] + [" ".join(vector)], "profile 0x00 index 0 document.context.application"),
        (lines[:i+1], "profile 0x00 index 0: expected V"),
    ]:
        try:
            compare(invalid)
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError(f"missed {diagnostic}")
    print("PASS  checked U8/U32/U64/U384, field, frame and path boundaries")
    print("PASS  256 profile dimensions and 2,304 exact Lean/Python history frames")


if __name__ == "__main__":
    test_wire()
