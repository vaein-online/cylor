"""Compare the actual Lean invocation log with the Python signer's v3 inputs."""

from pathlib import Path
import subprocess
from unittest.mock import patch

import cylor


class PublicSlot:
    """Synthetic material shared with CheckSigner.lean, with no XMSS key generation."""

    def __init__(self, signer, path):
        _, width, height, _, blocks = signer.params
        tag = 0
        for i in path:
            tag = 17 * tag + i + 1
        self.z = [cylor.U32(j) + bytes([tag]) * 60 for j in range(width + 1)]
        oid = cylor.U32(cylor.XMSS_OID[height])
        self.desc = self.z[0] + b"".join(
            oid + bytes([3 * tag + j]) * 128 for j in range(blocks)
        )


def synthetic_root(data):
    value = 0
    for byte in data:
        value = (31 * value + byte) % 256
    return bytes([value]) * 64


def expected(code):
    """Enumerate expected invocations independently of the allocator."""
    if code == 0x12:
        yield (0,), None                 # interrupted before activation
        yield (1,), None
        for i in range(1, 2048):         # before signing at 0, after signing at 1
            yield (1, i), i
        yield (2,), None
        yield (2, 0), 0
        yield (2, 1), 0                  # unfinished repeat of the same request
    elif code == 0x00:
        for i in range(512):             # attempt 513 must have no effect
            yield (i,), i
    elif code == 0x22:
        yield (0,), None
        yield (0, 0), None
        yield (0, 0, 0), 0


def compare(lines):
    rows = iter(lines)
    count = 0
    for code in (0x12, 0x00, 0x22):
        signer = cylor.Signer(bytes(64), code)
        if next(rows, "") != f"PK {code} {signer.PK.hex()}":
            raise ValueError(f"profile {code:#04x} public key mismatch")
        seen = set()
        for address, request in expected(code):
            path, i = address[:-1], address[-1]
            block, leaf = divmod(i, signer.params[3])
            tag = f"profile {code:#04x} address {address}"
            fields = next(rows, "").split()
            if len(fields) != 4 or fields[:3] != [".".join(map(str, address)), str(block), str(leaf)]:
                raise ValueError(f"{tag} expected block {block} leaf {leaf}, got {fields[:3]}")
            physical = (path, block, leaf)
            if physical in seen:
                raise ValueError(f"{tag} repeated physical position")
            seen.add(physical)
            if request is None:
                want = signer.child_input(path, i)
            else:
                want = signer.message_input(path, i, b"\0\x80\xff", cylor.U32(request) + b"\0\xff")
            got = bytes.fromhex(fields[3])
            if want != got:
                offset = next((k for k, (a, b) in enumerate(zip(want, got)) if a != b),
                              min(len(want), len(got)))
                raise ValueError(f"{tag} different XMSS input at byte {offset}")
            count += 1
    if next(rows, None) is not None or count != 2567:
        raise ValueError(f"unexpected log length after {count} invocations")


def test_signer():
    project = Path(__file__).resolve().parents[1] / "lean"
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "CheckSigner.lean"],
        cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout[-3000:])
    # Exercise the independent Signer methods with fixed public inputs.
    with patch.object(cylor, "Slot", PublicSlot), \
         patch.object(cylor.Signer, "K", return_value=b"M" * 64), \
         patch.object(cylor, "sha3_512", synthetic_root):
        lines = result.stdout.splitlines()
        compare(lines)

        # Check that the comparator sees delivery-only logs, changed bytes
        # and a leaf wrap that incorrectly stays in the first block.
        lost = next(i for i, row in enumerate(lines) if row.startswith("1.1 "))
        wrap = next(i for i, row in enumerate(lines) if row.startswith("1.1024 "))
        wrong = lines[wrap].replace("1.1024 1 0 ", "1.1024 0 0 ")
        for damage, diagnostic in [
            (lines[:lost] + lines[lost + 1:], "(1, 1) expected block"),
            (lines[:lost] + [lines[lost][:-2] + "00"], "(1, 1) different XMSS input"),
            (lines[:wrap] + [wrong], "(1, 1024) expected block 1 leaf 0"),
        ]:
            try:
                compare(damage)
            except ValueError as error:
                if diagnostic not in str(error):
                    raise
            else:
                raise ValueError(f"missed {diagnostic}")
    print("PASS  signer: 2,567 XMSS inputs, block and slot rollover, interruptions and exhaustion")


if __name__ == "__main__":
    test_signer()
