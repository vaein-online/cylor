"""Generate binary conformance fixtures and check the Lean v3/revision 2 readers."""

import argparse
from dataclasses import dataclass
from hashlib import shake_256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import cylor
from cylor import U8, U32
import history


@dataclass(frozen=True)
class Case:
    name: str
    profile: int
    kind: str
    data: bytes
    expected: str = "reject"
    count: int = 0  # only used for bridges


def path_text(address):
    return ".".join(map(str, address))


def published():
    """Use the public seeds, documents and addresses from the two specifications."""
    s = cylor.Signer(bytes(range(64)), 0x22)
    sig = s.sign(b"example", U32(0))
    if cylor.sha512(sig).hex() != (
        "3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011a"
        "fd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999"
    ):
        raise ValueError("v3 signature vector mismatch")
    yield Case("v3-key", 0x22, "key", s.PK, "ok 34")
    yield Case("v3-signature", 0x22, "signature", sig, "ok 0.0.0")
    # Corruption in the authentication path leaves the encoding well formed.
    damaged = sig[:-1] + U8(sig[-1] ^ 1)
    if cylor.verify(s.PK, b"example", U32(0), damaged) is not None:
        raise ValueError("Python authenticated a damaged signature")
    yield Case("v3-damaged-auth", 0x22, "signature", damaged, "ok 0.0.0")

    seed = cylor.sha512(b"Cylor history revision 2 public example")
    s = cylor.Signer(seed, 0x22)
    h = history.History(s.PK, b"history demonstration")
    m, c = b"record 0", h.genesis.commitment
    package = history.index(0) + c + s.sign(h.context(0, c), m)
    if cylor.sha512(package).hex() != (
        "24e2b0fcc1625591ee84908a425fbc42c69ecbdaca12b66f6a7846644be157e5"
        "74e8b9e148169c8852f2f1f3075335fe25b4ec8a4f3e88facf1e0382b49d3c51"
    ):
        raise ValueError("history package vector mismatch")
    entry = h.inspect(history.Record(m, package))
    yield Case("history-key", 0x22, "key", s.PK, "ok 34")
    yield Case("history-package", 0x22, "package", package, "ok 0 0.0.0")
    yield Case("history-skip", 0x22, "skip", entry.skip, "ok 0.0.0")


def replace_u32(data, offset, n):
    return data[:offset] + U32(n) + data[offset + 4:]


def synthetic(code, address):
    """Distinct opaque fields without building a tree for the larger profiles."""
    d, b, h, leaves, blocks = cylor.decode_profile(code)
    _, _, desc_size, sig_size = cylor.sizes(code)
    oid = cylor.XMSS_OID[h]

    def fill(label, length):
        return shake_256(U8(code) + label.encode()).digest(length)

    def descriptor(level):
        return fill(f"endpoint-{level}", 64) + b"".join(
            U32(oid) + fill(f"block-{level}-{t}", 128) for t in range(blocks)
        )

    def record(level, position):
        child = descriptor(level + 1) if level + 1 < d else b""
        sig = U32(position % leaves) + fill(f"xmss-{level}", sig_size - 4)
        return U32(position) + fill(f"disclosure-{level}", 64) + child + sig

    prefix = f"p{code:02x}-"

    def case(name, kind, data, expected="reject", count=0):
        return Case(prefix + name, code, kind, data, expected, count)

    root = descriptor(0)
    pk = U32(3) + U8(code) + fill("instance", 64) + root
    records = [record(level, i) for level, i in enumerate(address)]
    sig = U8(code) + b"".join(records)
    k = history.History(pk, b"fixtures").ordinal(address)
    package = history.index(k) + fill("before", 64) + sig
    skip = cylor.path(address) + fill("digest", 64)
    path = path_text(address)
    yield case("key", "key", pk, f"ok {code}")
    yield case("descriptor", "descriptor", root, f"ok {blocks}")
    yield case("signature", "signature", sig, f"ok {path}")
    yield case("package", "package", package, f"ok {k} {path}")
    yield case("skip", "skip", skip, f"ok {path}")
    yield case("message", "message", records[-1], f"ok {address[-1]} {address[-1] % leaves}")
    if d > 1:
        yield case("child", "child", records[0], f"ok {address[0]} {address[0] % leaves}")

    # Use another registered identifier in the last block, including at depth.
    wrong = 5 if oid == 4 else 4
    offset = 64 + (blocks - 1) * 132
    yield case("bad-root-oid", "key", replace_u32(pk, 69 + offset, wrong))
    yield case("bad-bottom-digit", "signature", U8(code) + b"".join(records[:-1]) + record(d - 1, b))
    yield case("bad-skip-digit", "skip", replace_u32(skip, 4 * (d - 1), b))
    yield case("bad-leaf", "message", replace_u32(records[-1], 68, leaves))
    if d > 1:
        pos = 1 + (d - 2) * len(records[0]) + 68
        yield case("bad-child-oid", "signature", replace_u32(sig, pos + offset, wrong))
        yield case("bad-child-digit", "signature", U8(code) + record(0, b) + b"".join(records[1:]))
        yield case("wrong-child-leaf", "signature",
                   replace_u32(sig, pos + desc_size, (address[-2] % leaves) ^ 1))
    if code == 0:
        # 0x00 and 0x01 have identical record sizes and permit position 511.
        yield case("same-size-profile", "signature", U8(1) + sig[1:])
    if code != 0x22:
        return

    if (len(pk), len(sig), len(package), len(skip)) != (397, 28137, 28249, 76):
        raise ValueError("profile 0x22 sizes")
    yield case("bad-version", "key", replace_u32(pk, 0, 2))
    yield case("short-header", "key", pk[:4])
    yield case("unsupported-oid", "descriptor", replace_u32(root, 64, 1))
    yield case("extra-block", "descriptor", root + root[-132:])
    yield case("wrong-profile", "signature", U8(0x12) + sig[1:])
    yield case("extra-child", "signature", U8(code) + records[0] + sig[1:])
    yield case("missing-child", "signature", U8(code) + b"".join(records[1:]))
    yield case("wrong-bottom-leaf", "signature",
               replace_u32(sig, len(sig) - sig_size, (address[-1] % leaves) ^ 1))
    yield case("wrong-package-profile", "package", package[:112] + U8(0x23) + sig[1:])
    # Impossible signed claims must remain representable by the byte reader.
    last = 2**384 - 1
    yield case("max-index", "package", history.index(last) + package[48:], f"ok {last} {path}")
    for kind, data in (("key", pk), ("descriptor", root), ("child", records[0]),
                       ("message", records[-1]), ("signature", sig), ("package", package),
                       ("skip", skip)):
        yield case(f"short-{kind}", kind, data[:-1])
        yield case(f"extra-{kind}", kind, data + b"\0")

    first = cylor.path([0] * d) + fill("first", 64)
    bridge = first + skip
    yield case("bridge", "bridge", bridge, f"ok 0.0.0 {path}", 2)
    yield case("empty", "bridge", b"", "ok", 0)
    yield case("wrong-count", "bridge", bridge, count=1)
    yield case("remainder", "bridge", bridge + b"\0", count=2)
    yield case("huge-count", "bridge", bridge, count=last)
    yield case("bad-entry", "bridge", replace_u32(bridge, len(first) + 4, b), count=2)


def fixtures(include_published):
    for code, address in (
        (0x00, [511]), (0x22, [1023, 1024, 2047]), (0x16, [32767, 0]),
        (0x18, [65536, 131071]), (0xff, [2**24 - 1] * 16),
    ):
        yield from synthetic(code, address)
    if include_published:
        yield from published()


def check(directory, include_published):
    project = Path(__file__).resolve().parents[1] / "lean"
    directory.mkdir(parents=True, exist_ok=True)
    manifest, expected = [], []
    for c in fixtures(include_published):
        filename = c.name + ".bin"
        (directory / filename).write_bytes(c.data)
        request = f"{filename}\t{c.profile}\t{c.kind}\t{c.count}"
        manifest.append(f"{request}\t{c.expected}\n")
        expected.append(f"{filename} {c.expected}")
    (directory / "cases.tsv").write_text("".join(manifest))
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "CheckRecords.lean",
         str(directory.resolve())], cwd=project, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout[-3000:])
    for want, got in zip(expected, result.stdout.splitlines(), strict=True):
        if want != got:
            raise ValueError(f"expected {want}, got {got}")
    print(f"PASS  256 record layouts and {len(expected)} binary fixtures checked against Lean")


def test_records():
    with TemporaryDirectory() as tmp:
        check(Path(tmp), False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump", type=Path, help="retain raw files and cases.tsv")
    parser.add_argument("--published", action="store_true", help="generate real public vectors too")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(args.dump or Path(tmp), args.published)
