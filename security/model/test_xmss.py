"""Compare native Lean XMSS with the Python model using disposable public seeds.

make crypto runs offline. make xmss-reference also regenerates the published
triples, passes them through Lean, and checks the new fixtures with pinned C.
"""
import argparse
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import cylor
from cylor import U32, sha512
from test_crypto import Seeds, run


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def flip(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset+1:]


def verify(profile, q, key, msg, sig, expected, **kwargs):
    verdict = run(["xmss-verify", profile, q], key, msg, sig, **kwargs)
    require(verdict == bytes([expected]), f"profile {profile:#x} leaf {q}: expected {expected}")


def check(profile, q, key, msg, sig):
    _, _, h, size, _ = cylor.decode_profile(profile)
    oid, length = {10: (4, 9092), 16: (5, 9476), 20: (6, 9732)}[h]
    require(len(key) == 132 and key[:4] == U32(oid), "wrong XMSS key")
    require(len(sig) == length and sig[:4] == U32(q), "wrong XMSS signature")
    require(cylor.xmss_verify(key, h, q, msg, sig), "Python verification")
    verify(profile, q, key, msg, sig, True)
    # Even a genuine signature must be rejected for another expected leaf.
    verify(profile, q ^ 1, key, msg, sig, False)
    verify(profile, q, key, msg + b"\0", sig, False)
    for bad in (key[:-1], key + b"\0", flip(key, 4), flip(key, 131),
                U32(oid % 3 + 4) + key[4:], U32(0) + key[4:]):
        verify(profile, q, bad, msg, sig, False)
    for bad in (sig[:-1], sig + b"\0", U32(q ^ 1) + sig[4:],
                flip(sig, 4), flip(sig, 68), flip(sig, 8452), flip(sig, len(sig) - 1)):
        verify(profile, q, key, msg, bad, False)
    for index in (size, 2**32 - 1):
        verify(profile, index, key, msg, U32(index) + sig[4:], False)


def check_provider(key, msg, sig):
    # A well-shaped record reaches SHA-512. Framing or leaf mismatches
    # must yield false even if the very first digest would fail.
    with TemporaryDirectory() as tmp:
        config = Path(tmp) / "null.cnf"
        config.write_text("openssl_conf = init\n[init]\nproviders = providers\n"
                          "[providers]\nnull = no_digests\n[no_digests]\nactivate = 1\n")
        env = dict(os.environ, OPENSSL_CONF=str(config))
        run(["xmss-verify", 0x12, 0], key, msg, sig, env=env, error=b"OpenSSL digest failed")
        verify(0x12, 1, key, msg, sig, False, env=env)
        verify(0x12, 0, flip(key, 3), msg, sig, False, env=env)
        verify(0x12, 0, key, msg, sig[:-1], False, env=env)


def full_block():
    master = sha512(b"Cylor v3 XMSS public fixture")
    messages = (b"first\0leaf", bytes(range(256)))
    raw = run(["xmss-block"], master, *messages)
    require(len(raw) == 132 + 2*9092, "Lean output size")
    # Skip the unrelated blocks, then build the selected tree in full.
    with patch.object(cylor, "Xmss", Seeds):
        seed = cylor.Signer(master, 0x12).slot((17,)).keys[1].material
    tree = cylor.Xmss(seed[:64], seed[64:128], seed[128:], 10)
    key = raw[:132]
    require(key == tree.public_key, "height 10 public key differs")
    triples = []
    for q, msg, sig in [(0, messages[0], raw[132:132+9092]), (1023, messages[1], raw[132+9092:])]:
        require(tree.sign(q, msg) == sig, f"height 10 signature differs at leaf {q}")
        check(0x12, q, key, msg, sig)
        if q == 0:
            check_provider(key, msg, sig)
        else:
            # The same physical tree height can serve a shorter slot.
            verify(0x00, q, key, msg, sig, False)
        triples.append((key, msg, sig))
    print("PASS  Lean and Python generated the same full height-10 key and both endpoint signatures")
    return seed, triples


def single_path(h, q):
    """One WOTS+ key and synthetic sibling digests. No other leaves exist."""
    label = U32(h) + U32(q)
    sk, prf, pub = [sha512(tag + label) for tag in (b"sk", b"prf", b"pub")]
    msg = b"path\0" + label
    seed = cylor.Pub(pub)
    node, = cylor._leaves((sk, pub, q, q+1))
    auth = [sha512(b"sibling" + label + U32(k)) for k in range(h)]
    root = seed.climb(node, q, auth)
    key = U32(cylor.XMSS_OID[h]) + root + pub
    r = sha512(cylor.PAD[3] + prf + q.to_bytes(32, "big"))
    ds = cylor.digits(cylor.h_msg(r, root, q, msg))
    ots = b"".join(seed.chain(cylor.wots_sk(sk, pub, q, j), 0, d, q, j)
                   for j, d in enumerate(ds))
    return key, msg, U32(q) + r + ots + b"".join(auth)


def published(directory):
    """Check the model corpus and rebuild all three §9 XMSS records in Lean."""
    inputs, expected = [], []
    for i in range(33):
        key, msg, sig = [(directory / f"{i:03d}.{ext}").read_bytes()
                         for ext in ("pk", "msg", "sig")]
        q = int.from_bytes(sig[:4], "big")
        verify(0x22, q, key, msg, sig, True)
        verify(0x22, q, key, msg, flip(sig, 4 + (i * 131) % (len(sig) - 4)), False)
        if i < 3:
            inputs.append(msg)
            expected.extend([key, sig])
    result = run(["xmss-published"], bytes(range(64)), *inputs)
    require(result == b"".join(expected), "published XMSS block mismatch")
    print("PASS  Lean reproduced all three §9 XMSS records and checked 33 triples and 33 mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", type=Path, help="read check.py --dump triples")
    parser.add_argument("--dump", type=Path, help="write public triples for reference_check")
    args = parser.parse_args()
    seed, triples = full_block()
    for profile, h in [(0x07, 16), (0x0B, 20)]:
        for q in (0, (2**h - 1) // 3, 2**h - 1):
            triple = single_path(h, q)
            check(profile, q, *triple)
            triples.append(triple)
        print(f"PASS  height {h} verified three single paths and rejected malformed records")
    if args.published:
        published(args.published)
    if args.dump:
        args.dump.mkdir(parents=True, exist_ok=True)
        (args.dump / "000.seed").write_bytes(seed)
        for i, triple in enumerate(triples):
            for ext, data in zip(("pk", "msg", "sig"), triple):
                (args.dump / f"{i:03d}.{ext}").write_bytes(data)
        print(f"Wrote {len(triples)} XMSS triples to {args.dump}")


if __name__ == "__main__":
    main()
