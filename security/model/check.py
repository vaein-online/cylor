"""Checks on the executable model. Run: python3 check.py [--dump DIR]

1. the spec §9 test vector, byte for byte
2. honest signatures verify, in any order, across block and slot boundaries
3. every altered signature is rejected: each of the 28,137 bytes, every other profile
   byte, other context, other message, other root, truncation, trailing data
4. records cut from several valid signatures and glued together verify only when the
   result is itself a signature the signer released
5. the disclosure chain links neighbouring positions

--dump DIR also writes every XMSS (key, input, signature) triple used, for the reference
verifier (see ../Makefile, target `reference`).
"""
import hashlib
import itertools
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor

from cylor import (F, U8, U32, Signer, decode_profile, link_fn, path, sha3_512, sizes,
                   verify)

CTX = b"example"
ok = True


def report(name, passed, detail=""):
    global ok
    ok &= bool(passed)
    print(("PASS  " if passed else "FAIL  ") + name + (("  " + detail) if detail else ""))


def split(profile, sig):
    """detached signature -> list of records (bytes), without the profile byte"""
    d, b, h, s, g = decode_profile(profile)
    _, _, D, L = sizes(profile)
    recs, pos = [], 1
    for lvl in range(d):
        n = 68 + L + (D if lvl < d - 1 else 0)
        recs.append(sig[pos:pos + n])
        pos += n
    assert pos == len(sig)
    return recs


_job = {}


def _init(pk, ctx, m, sig):
    _job.update(pk=pk, ctx=ctx, m=m, sig=sig)


def _flip_range(args):
    lo, hi, seed = args
    rnd = random.Random(seed)
    accepted = []
    for pos in range(lo, hi):
        bad = bytearray(_job["sig"])
        bad[pos] ^= 1 << rnd.randrange(8)
        if verify(_job["pk"], _job["ctx"], _job["m"], bytes(bad)) is not None:
            accepted.append(pos)
    return accepted


def main():
    dump = sys.argv[sys.argv.index("--dump") + 1] if "--dump" in sys.argv else None

    # 1. test vector ---------------------------------------------------------
    s = Signer(bytes(range(64)), 0x22)
    sig0 = s.sign(CTX, U32(0))
    report("vector: root identifier R", s.R.hex() ==
           "cd9ceb68e2a839f9cca3ec35cf6e53bcef0ccc9d59322c782f7c799091ab74fd"
           "858a7239bff12ec1d77da488c98f73f9548dc508b8e8ce40a1c1fe140e1764a4")
    report("vector: SHA-512 of the signature", hashlib.sha512(sig0).hexdigest() ==
           "3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011a"
           "fd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999")
    report("vector: sizes", (len(s.PK), len(sig0)) == (397, 28137))

    # 2. honest signatures ---------------------------------------------------
    addrs = [(0, 0, 1), (0, 0, 8), (0, 0, 9), (0, 0, 1023), (0, 0, 1024), (0, 0, 2047),
             (0, 1, 0), (0, 1, 3), (1, 0, 5), (2047, 2047, 2047)]
    sigs = {(0, 0, 0): (U32(0), sig0)}
    for n, a in enumerate(addrs, 1):
        sigs[a] = (U32(n), s.sign_at(a, CTX, U32(n)))
    report("honest: all addresses verify, checked in reverse order",
           all(verify(s.PK, CTX, m, sg) == a for a, (m, sg) in reversed(list(sigs.items()))),
           f"{len(sigs)} signatures incl. block boundary 1023/1024 and the last position")

    for prof, positions in ((0x00, [(0,), (511,)]), (0x13, [(0, 0), (1, 4095), (4095, 1024)])):
        t = Signer(bytes(range(64)), prof)
        good = all(verify(t.PK, CTX, b"m", t.sign_at(a, CTX, b"m")) == a for a in positions)
        d, b, h, _, g = decode_profile(prof)
        report(f"honest: profile 0x{prof:02x}", good, f"{d} layer(s) of {b}, {g} key(s) per slot")

    # a 512-position slot sits in a 1,024-leaf XMSS tree: leaf 512 exists but is out of range
    t = Signer(bytes(range(64)), 0x00)
    r = bytes(64)
    x = t.slot(()).keys[0].sign(512, F(b"message", t.R, b"", U32(512), r, CTX, b"m"))
    report("reject: position 512 of a 512-position slot, signed with the real key",
           verify(t.PK, CTX, b"m", U8(0) + U32(512) + r + x) is None)

    # 3. altered signatures --------------------------------------------------
    m0 = U32(0)
    report("reject: other context", verify(s.PK, b"exampld", m0, sig0) is None)
    report("reject: other message", verify(s.PK, CTX, U32(1), sig0) is None)
    report("reject: all 255 other profile bytes",
           all(verify(s.PK, CTX, m0, U8(p) + sig0[1:]) is None for p in range(256) if p != 0x22))
    report("reject: truncated, extended", verify(s.PK, CTX, m0, sig0[:-1]) is None
           and verify(s.PK, CTX, m0, sig0 + b"\0") is None)
    other = Signer(bytes(range(1, 65)), 0x22)
    report("reject: another root", verify(other.PK, CTX, m0, sig0) is None)
    spoof = s.PK[:5] + other.PK[5:69] + s.PK[69:]          # same keys, other instance value
    report("reject: root with altered instance value", verify(spoof, CTX, m0, sig0) is None)

    n = len(sig0)
    step = 256
    with ProcessPoolExecutor(os.cpu_count(), initializer=_init,
                             initargs=(s.PK, CTX, m0, sig0)) as pool:
        jobs = [(lo, min(n, lo + step), lo) for lo in range(0, n, step)]
        accepted = [p for part in pool.map(_flip_range, jobs) for p in part]
    report("reject: one flipped bit in each of the %d signature bytes" % n, not accepted,
           f"accepted at {accepted[:5]}" if accepted else "")

    # 4. splicing ------------------------------------------------------------
    pool_addrs = [(0, 0, 0), (0, 0, 8), (0, 1, 3), (1, 0, 5)]
    released = {sigs[a][1] for a in pool_addrs}
    recs = [split(0x22, sigs[a][1]) for a in pool_addrs]
    tried = wrong = 0
    for pick in itertools.product(range(len(pool_addrs)), repeat=3):
        glued = U8(0x22) + b"".join(recs[pick[lvl]][lvl] for lvl in range(3))
        for a in pool_addrs:
            tried += 1
            got = verify(s.PK, CTX, sigs[a][0], glued)
            should = glued in released and glued == sigs[a][1]
            wrong += (got is not None) != should
    report("splice: glued records verify only as a released signature", wrong == 0,
           f"{tried} combinations")

    # a child certificate's XMSS signature offered as a message signature, and back
    _, _, D, L = sizes(0x22)
    child = recs[0][1]                                        # level-1 child record of (0,0,0)
    as_msg = U8(0x22) + recs[0][0] + recs[0][1] + child[:68] + child[68 + D:]
    report("splice: certificate reused as a message record",
           all(verify(s.PK, CTX, m, as_msg) is None for m in (m0, child[68:68 + D])))

    # a certificate is a function of the seed: a second signer rebuilds the same bytes
    again = Signer(bytes(range(64)), 0x22)
    report("deterministic: a rebuilt signer issues the same child certificates",
           again.child_record((), 0) == recs[0][0] and again.child_record((0,), 0) == recs[0][1])

    # 5. disclosure chain ----------------------------------------------------
    r8, r9 = split(0x22, sigs[(0, 0, 8)][1])[2][4:68], split(0x22, sigs[(0, 0, 9)][1])[2][4:68]
    link = link_fn(s.cfg, s.N, (0, 0))
    report("chain: hashing disclosure 9 once gives disclosure 8", link(r9) == r8)

    # XMSS triples for the reference verifier --------------------------------
    if dump:
        os.makedirs(dump, exist_ok=True)
        k = 0
        for a, (m, sg) in sigs.items():
            D_cur, P = s.PK[69:], ()
            for lvl, rec in enumerate(split(0x22, sg)):
                i, r = int.from_bytes(rec[:4], "big"), rec[4:68]
                if lvl < 2:
                    dchild, xsig = rec[68:68 + D], rec[68 + D:]
                    inp = F(b"child", s.R, path(P), U32(i), r, dchild)
                else:
                    xsig = rec[68:]
                    inp = F(b"message", s.R, path(P), U32(i), r, CTX, m)
                t = i // 1024
                for ext, data in (("pk", D_cur[64 + 132 * t:196 + 132 * t]), ("msg", inp),
                                  ("sig", xsig)):
                    with open(os.path.join(dump, f"{k:03d}.{ext}"), "wb") as f:
                        f.write(data)
                k += 1
                P += (i,)
                if lvl < 2:
                    D_cur = dchild
        with open(os.path.join(dump, "000.seed"), "wb") as f:   # seeds of root key 0
            f.write(b"".join(s.K(lbl, (), U32(0), 64)
                             for lbl in (b"xmss-sk", b"xmss-prf", b"xmss-pub")))
        print(f"wrote {k} XMSS triples to {dump}")

    print("\nALL CHECKS PASSED" if ok else "\nSOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
