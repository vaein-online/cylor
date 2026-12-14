"""Checks on the 256-bit candidate. Run: python3 test_profile256.py [--dump DIR]

Three kinds of check, kept apart on purpose:

  LAYOUT  lengths, offsets and version bytes only. No hash decides the outcome. The
          byte counts in compact.py are compared with each model's size table for all
          256 profiles and with real serialized keys and signatures at three profiles.
  CRYPTO  the outcome depends on real hashing: signatures made and verified by the
          models in this folder. One model checking itself: no second implementation,
          no security level.
  STATE   one signing call per physical leaf, whatever a chain keeps or loses.

--dump DIR also writes XMSS (key, input, signature) triples of the candidate for the
RFC 8391 reference verifier (see ../Makefile, target `reference256`).
"""
import hashlib
import itertools
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from unittest.mock import patch

import compact
import cylor
import cylor256
from compact import rebuild, sent, size, split, verify

SEED = bytes(range(64))
CTX = b"example"
P = 0x22                                   # three levels of 2,048 positions
MODEL = {3: cylor, 4: cylor256}
ok = True


def report(kind, name, passed, detail=""):
    global ok
    ok &= bool(passed)
    print(("PASS  " if passed else "FAIL  ") + f"{kind:6}  {name}" + (("  " + detail) if detail else ""))


def U32(x):
    return x.to_bytes(4, "big")


class Chain:
    """One root as a chain might hold it: the trusted key and the parent certificates it
    has verified. Only enough to exercise the byte counts; the transport is not designed here."""

    def __init__(self, PK):
        self.PK, self.certs = PK, []

    def accept(self, context, M, payload):
        version, profile = int.from_bytes(self.PK[:4], "big"), self.PK[4]
        signature = rebuild(version, profile, self.certs, payload)
        address = verify(self.PK, context, M, signature) if signature else None
        if address is not None:                      # the state moves only on success
            self.certs = split(version, profile, signature)[0]
        return address


def no_crypto(*args):
    raise AssertionError("a length check let malformed input reach XMSS verification")


def no_fallback(*args):
    raise AssertionError("a rejected signature was offered to the other version's verifier")


# ------------------------------------------------------------------ LAYOUT --
def layout():
    same = all(
        (z.public_key, z.detached, z.descriptor, z.xmss_signature) == MODEL[v].sizes(p)
        for v in (3, 4) for p in range(256) for z in [size(v, p)])
    report("LAYOUT", "byte counts equal each model's own size table", same,
           "256 profiles, both versions")

    a, c = size(3, P), size(4, P)
    report("LAYOUT", "version 3 figures", (a.public_key, a.detached, a.sent(1), a.sent(2))
           == (397, 28137, 18648, 9160), "397, 28,137, 18,648, 9,160")
    report("LAYOUT", "candidate message record: 4-byte position, 32-byte disclosure, 2,500-byte XMSS",
           (c.message_record, c.digest, c.xmss_signature) == (2536, 32, 2500)
           and c.message_record == 4 + c.digest + c.xmss_signature)
    report("LAYOUT", "candidate figures", (c.public_key, c.detached, c.sent(1), c.sent(2))
           == (205, 7945, 5240, 2536), "205, 7,945, 5,240, 2,536")
    rfc = {(4, 10): 2500, (4, 16): 2692, (4, 20): 2820, (3, 10): 9092, (3, 16): 9476, (3, 20): 9732}
    report("LAYOUT", "XMSS signature sizes equal RFC 8391 Table 3",
           all(size(v, p).xmss_signature == rfc[v, cylor.decode_profile(p)[2]]
               for v in (3, 4) for p in range(256)))

    exact = True
    for v in (3, 4):
        for p in (0x00, 0x10, 0x20):            # one, two and three levels of 512
            z, total = size(v, p), 0
            for slot in range(z.width ** (z.depth - 1)):      # every bottom slot in order
                changed, rest = 1, slot                       # path digits that differ from
                while rest and rest % z.width == 0:           # the slot before it
                    changed, rest = changed + 1, rest // z.width
                first = max(z.depth - 1 - changed, 0) if slot else 0
                total += z.sent(first) + (z.width - 1) * z.sent(z.depth - 1)
            exact &= total == round(z.average() * z.width ** z.depth)
    report("LAYOUT", "average per message equals a count over every bottom slot", exact,
           "profiles 0x00, 0x10 and 0x20, both versions")

    rnd, cases, wrong, shared = random.Random(256), 0, 0, []
    for v in (3, 4):
        for p in range(256):
            z = size(v, p)
            signature = bytes([p]) + rnd.randbytes(z.detached - 1)
            certs, message = split(v, p, signature)
            lengths = [z.sent(held) for held in range(z.depth)]
            wrong += len(set(lengths)) != z.depth          # the length names the case
            wrong += len(message) != z.message_record or any(len(x) != z.child_record for x in certs)
            for held in range(z.depth):
                payload = sent(v, p, signature, held)
                cases += 1
                wrong += len(payload) != z.sent(held)
                wrong += rebuild(v, p, certs, payload) != signature
                wrong += held > 0 and rebuild(v, p, certs[:held - 1], payload) is not None
                wrong += rebuild(v, p, certs, payload[:-1]) is not None
                wrong += rebuild(v, p, certs, payload + b"\0") is not None
            wrong += split(v, p, signature[:-1]) is not None or split(v, p, signature + b"\0") is not None
            wrong += split(v, p, bytes([p ^ 1]) + signature[1:]) is not None
            if v == 4:
                both = set(lengths) & {size(3, p).sent(held) for held in range(z.depth)}
                shared += [(p, n) for n in both]
    report("LAYOUT", "cut and rejoin synthetic signatures; reject one byte short, one byte long, "
           "a missing certificate", wrong == 0,
           f"512 signatures, {cases:,} cases over 256 profiles and both versions")
    report("LAYOUT", "under one profile byte no length is valid in both versions", not shared,
           f"shared: {shared[:3]}" if shared else "")

    # Malformed input must be refused on its length, before any XMSS work.
    h, g = cylor.decode_profile(P)[2], cylor.decode_profile(P)[4]
    key4 = U32(4) + bytes([P]) + bytes(32) + bytes(32) + (U32(1) + bytes(64)) * g
    key3 = U32(3) + bytes([P]) + bytes(64) + bytes(64) + (U32(4) + bytes(128)) * g
    assert (len(key4), len(key3), h) == (c.public_key, a.public_key, 10)
    lengths = sorted({0, 1, c.detached - 1, c.detached + 1, c.sent(1), c.sent(2), c.sent(2) + 1,
                      a.detached, a.sent(1), a.sent(2)})
    bad_keys = {
        "one byte short": key4[:-1], "one byte long": key4 + b"\0",
        "version 3 key relabelled as 4": U32(4) + key3[4:],
        "version 3 XMSS identifiers": key4.replace(U32(1) + bytes(64), U32(4) + bytes(64)),
        **{f"version {v}": U32(v) + key4[4:] for v in (0, 1, 2, 3, 5)},
    }
    with patch.object(cylor256, "xmss_verify", no_crypto), patch.object(cylor, "xmss_verify", no_crypto):
        short = all(cylor256.verify(key4, CTX, b"m", bytes([P]) + bytes(n - 1) if n else b"") is None
                    for n in lengths)
        profile = all(cylor256.verify(key4, CTX, b"m", bytes([q]) + bytes(c.detached - 1)) is None
                      for q in range(256) if q != P)
        keys = all(cylor256.verify(k, CTX, b"m", bytes([P]) + bytes(c.detached - 1)) is None
                   for k in bad_keys.values())
        cross = (cylor.verify(key4, CTX, b"m", bytes([P]) + bytes(a.detached - 1)) is None
                 and cylor.verify(key3, CTX, b"m", bytes([P]) + bytes(c.detached - 1)) is None
                 and verify(key3, CTX, b"m", bytes([P]) + bytes(c.detached - 1)) is None
                 and verify(key4, CTX, b"m", bytes([P]) + bytes(a.detached - 1)) is None)
    report("LAYOUT", "reject malformed signature lengths before any XMSS work", short,
           f"{len(lengths)} lengths incl. the version 3 ones")
    report("LAYOUT", "reject all 255 other leading profile bytes before any XMSS work", profile)
    report("LAYOUT", "reject malformed and wrong-version keys before any XMSS work", keys,
           f"{len(bad_keys)} keys")
    report("LAYOUT", "reject the other version's signature length under each key", cross)


# ------------------------------------------------------------------ CRYPTO --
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
        if cylor256.verify(_job["pk"], _job["ctx"], _job["m"], bytes(bad)) is not None:
            accepted.append(pos)
    return accepted


def truncate(sig3, half):
    """A version 3 signature cut down to the candidate's layout: every 64-byte value loses
    one half, 67 of the 131 WOTS+ chains stay, XMSS identifiers 4 become 1."""
    cut = (lambda x: x[:32]) if half == 0 else (lambda x: x[32:])
    a, g = size(3, P), cylor.decode_profile(P)[4]
    certs, message = split(3, P, sig3)
    out = bytes([P])
    for rec in certs + [message]:
        out += rec[:4] + cut(rec[4:68])
        pos = 68
        if len(rec) == a.child_record:
            desc = rec[68:68 + a.descriptor]
            out += cut(desc[:64])
            for t in range(g):
                key = desc[64 + 132 * t:196 + 132 * t]
                out += U32(1) + cut(key[4:68]) + cut(key[68:])
            pos += a.descriptor
        x = rec[pos:]
        values = [x[68 + 64 * k:132 + 64 * k] for k in range(131 + 10)]
        out += x[:4] + cut(x[4:68]) + b"".join(cut(v) for v in values[:67] + values[131:])
    return out


def crypto(dump):
    s = cylor256.Signer(SEED, P)
    m0 = U32(0)
    sig0 = s.sign(CTX, m0)
    report("CRYPTO", "vector: root identifier R", s.R.hex() ==
           "f03749fd2f543eb6c1b5007599ae372e317299dfaf364a047f0dd7e77fcd491a")
    report("CRYPTO", "vector: SHA-256 of the detached signature", hashlib.sha256(sig0).hexdigest() ==
           "a09d67184be42fcff8987a7f61c3b27437677b808c6072eb1476f401224f124c")

    addrs = [(0, 0, 1), (0, 0, 8), (0, 0, 9), (0, 0, 1023), (0, 0, 1024), (0, 0, 2047),
             (0, 1, 0), (1, 0, 0), (2047, 2047, 2047)]
    sigs = {(0, 0, 0): (m0, sig0)}
    for n, a in enumerate(addrs, 1):
        sigs[a] = (U32(n), s.sign_at(a, CTX, U32(n)))
    report("CRYPTO", "honest: all addresses verify, checked in reverse order",
           all(cylor256.verify(s.PK, CTX, m, sg) == a for a, (m, sg) in reversed(list(sigs.items()))),
           f"{len(sigs)} signatures incl. block boundary 1023/1024, both rollovers, the last position")

    # Other shapes: one level of 512, and two levels of 4,096 with four XMSS keys per slot.
    real, far, small = [(len(s.PK), len(sig0)) == (205, 7945)], True, {}
    for p, positions in ((0x00, [(0,), (511,)]), (0x13, [(0, 0), (1, 4095), (4095, 1024)])):
        w = small[p] = cylor256.Signer(SEED, p)
        made = [w.sign_at(a, CTX, b"m") for a in positions]
        real.append(all((len(w.PK), len(x)) == (size(4, p).public_key, size(4, p).detached)
                        for x in made))
        far &= all(cylor256.verify(w.PK, CTX, b"m", x) == a for a, x in zip(positions, made))
    report("LAYOUT", "real keys and signatures have the counted lengths", all(real),
           "profiles 0x00, 0x13 and 0x22")
    report("CRYPTO", "honest: other shapes verify at their first and last positions", far,
           "one level of 512; two levels of 4,096 with four XMSS keys per slot")
    # a 512-position slot sits in a 1,024-leaf XMSS tree: leaf 512 exists but is out of range
    w = small[0x00]
    x = w.slot(()).keys[0].sign(512, cylor256.F(b"message", w.R, b"", U32(512), bytes(32), CTX, b"m"))
    report("LAYOUT", "reject: position 512 of a 512-position slot, signed with the real key",
           cylor256.verify(w.PK, CTX, b"m", bytes([0]) + U32(512) + bytes(32) + x) is None)

    report("CRYPTO", "reject: other context", cylor256.verify(s.PK, b"exampld", m0, sig0) is None)
    report("CRYPTO", "reject: other message", cylor256.verify(s.PK, CTX, U32(1), sig0) is None)
    report("LAYOUT", "reject: truncated, extended", cylor256.verify(s.PK, CTX, m0, sig0[:-1]) is None
           and cylor256.verify(s.PK, CTX, m0, sig0 + b"\0") is None)
    other = cylor256.Signer(bytes(range(1, 65)), P)
    report("CRYPTO", "reject: another root", cylor256.verify(other.PK, CTX, m0, sig0) is None)
    spoof = s.PK[:5] + other.PK[5:37] + s.PK[37:]          # same keys, other instance value
    report("CRYPTO", "reject: root with altered instance value",
           cylor256.verify(spoof, CTX, m0, sig0) is None)
    n, step = len(sig0), 128
    with ProcessPoolExecutor(os.cpu_count(), initializer=_init,
                             initargs=(s.PK, CTX, m0, sig0)) as pool:
        jobs = [(lo, min(n, lo + step), lo) for lo in range(0, n, step)]
        accepted = [p for part in pool.map(_flip_range, jobs) for p in part]
    report("CRYPTO", "reject: one flipped bit in each of the %d signature bytes" % n, not accepted,
           f"accepted at {accepted[:5]}" if accepted else "")

    # Records cut from several valid signatures and glued together.
    pool_addrs = [(0, 0, 0), (0, 0, 8), (0, 1, 0), (1, 0, 0)]
    recs = [certs + [message] for certs, message in (split(4, P, sigs[a][1]) for a in pool_addrs)]
    tried = wrong = 0
    for pick in itertools.product(range(len(pool_addrs)), repeat=3):
        glued = bytes([P]) + b"".join(recs[pick[lvl]][lvl] for lvl in range(3))
        for a in pool_addrs:
            tried += 1
            wrong += (cylor256.verify(s.PK, CTX, sigs[a][0], glued) is not None) != (glued == sigs[a][1])
    report("CRYPTO", "splice: glued records verify only as a released signature", wrong == 0,
           f"{tried} combinations")
    D = size(4, P).descriptor
    child = recs[0][1]                                    # the certificate of slot (0, 0)
    as_message = bytes([P]) + recs[0][0] + recs[0][1] + child[:36] + child[36 + D:]
    report("CRYPTO", "splice: certificate reused as a message record",
           all(cylor256.verify(s.PK, CTX, m, as_message) is None for m in (m0, child[36:36 + D])))

    r8, r9 = (split(4, P, sigs[a][1])[1][4:36] for a in ((0, 0, 8), (0, 0, 9)))
    report("CRYPTO", "disclosures: hashing disclosure 9 once with SHA3-256 gives disclosure 8",
           cylor256.link_fn(s.cfg, s.N, (0, 0))(r9) == r8)

    # The same transactions through both versions: what is sent, and what a chain rebuilds.
    t = cylor.Signer(SEED, P)
    sigs3 = {a: t.sign_at(a, CTX, sigs[a][0]) for a in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]}
    plan = [((0, 0, 0), 0, "first use"), ((0, 0, 1), 2, "steady state"),
            ((0, 1, 0), 1, "rollover of the bottom slot"), ((1, 0, 0), 0, "rollover of the middle slot")]
    for v, key, signed in ((3, t.PK, sigs3), (4, s.PK, {a: sigs[a][1] for a in sigs3})):
        chain, z, good, lengths = Chain(key), size(v, P), True, []
        for address, held, _ in plan:
            payload = sent(v, P, signed[address], held)
            lengths.append(len(payload))
            good &= len(payload) == z.sent(held)
            good &= rebuild(v, P, chain.certs, payload) == signed[address]
            good &= chain.accept(CTX, sigs[address][0], payload) == address
        before = list(chain.certs)                       # now on the path (1, 0)
        stale = sent(v, P, signed[(0, 0, 1)], 2)           # a record of slot (0, 0), no certificates
        good &= chain.accept(CTX, sigs[(0, 0, 1)][0], stale) is None and chain.certs == before
        report("CRYPTO", f"version {v}: a chain rebuilds and verifies what is sent", good,
               ", ".join(f"{n:,}" for n in lengths) + " bytes")
    digests = [hashlib.sha256(sent(4, P, sigs[a][1], held)).hexdigest()[:16] for a, held, _ in plan]
    report("CRYPTO", "vector: SHA-256 of the four candidate payloads", digests ==
           ["a09d67184be42fcf", "bf5b658f2196c98f", "f0df0caf06a71a38", "d21283b294b6a66f"],
           " ".join(digests))

    # Mixed versions, same seed, same profile, same context and message.
    sig3 = sigs3[(0, 0, 0)]
    report("CRYPTO", "dispatch: each key accepts its own version at (0,0,0)",
           verify(t.PK, CTX, m0, sig3) == (0, 0, 0) == verify(s.PK, CTX, m0, sig0))
    report("LAYOUT", "mixed: a real signature of the other version is refused on its length",
           cylor256.verify(s.PK, CTX, m0, sig3) is None and cylor.verify(t.PK, CTX, m0, sig0) is None
           and verify(s.PK, CTX, m0, sig3) is None and verify(t.PK, CTX, m0, sig0) is None)
    report("LAYOUT", "mixed: a real key of the other version is refused on its version bytes",
           cylor256.verify(t.PK, CTX, m0, sig0) is None and cylor.verify(s.PK, CTX, m0, sig3) is None)
    report("LAYOUT", "dispatch: key versions other than 3 and 4 are refused",
           all(verify(U32(v) + s.PK[4:], CTX, m0, sig0) is None for v in (0, 1, 2, 5, 2 ** 32 - 1)))
    cut_key = [U32(4) + bytes([P]) + half(t.PK[5:69]) + half(t.PK[69:133]) + b"".join(
        U32(1) + half(t.PK[137 + 132 * k:201 + 132 * k]) + half(t.PK[201 + 132 * k:265 + 132 * k])
        for k in range(2)) for half in (lambda x: x[:32], lambda x: x[32:])]
    cuts = [truncate(sig3, half) for half in (0, 1)]
    report("LAYOUT", "truncation: a cut-down version 3 signature has the candidate's exact layout",
           all(len(x) == size(4, P).detached and split(4, P, x) for x in cuts)
           and all(len(k) == size(4, P).public_key for k in cut_key))
    report("CRYPTO", "truncation: rejected under the candidate key of the same seed",
           all(verify(s.PK, CTX, m0, x) is None for x in cuts))
    report("CRYPTO", "truncation: rejected even under a version 3 key cut down the same way",
           all(verify(k, CTX, m0, x) is None for k, x in zip(cut_key, cuts)))

    # Rejections of both kinds: on the length, and in XMSS with the right length.
    damaged3 = sig3[:-1] + bytes([sig3[-1] ^ 1])
    with patch.dict(compact.VERIFIERS, {3: no_fallback}):
        alone4 = all(verify(s.PK, CTX, m0, x) is None for x in (sig3, sig0[:-1], *cuts))
    with patch.dict(compact.VERIFIERS, {4: no_fallback}):
        alone3 = all(verify(t.PK, CTX, m0, x) is None for x in (sig0, sig3[:-1], damaged3))
    report("CRYPTO", "no fallback: after a rejection the other verifier is never called",
           alone4 and alone3, "rejections on length and inside XMSS")

    if dump:
        os.makedirs(dump, exist_ok=True)
        z, k = size(4, P), 0
        for a, (m, sg) in sigs.items():
            D_cur, path_ = s.PK[37:], ()
            certs, message = split(4, P, sg)
            for lvl, rec in enumerate(certs + [message]):
                i, r = int.from_bytes(rec[:4], "big"), rec[4:36]
                if lvl < 2:
                    dchild, xsig = rec[36:36 + z.descriptor], rec[36 + z.descriptor:]
                    inp = cylor256.F(b"child", s.R, cylor256.path(path_), U32(i), r, dchild)
                else:
                    xsig = rec[36:]
                    inp = cylor256.F(b"message", s.R, cylor256.path(path_), U32(i), r, CTX, m)
                block = i // 1024
                for ext, data in (("pk", D_cur[32 + 68 * block:100 + 68 * block]), ("msg", inp),
                                  ("sig", xsig)):
                    with open(os.path.join(dump, f"{k:03d}.{ext}"), "wb") as f:
                        f.write(data)
                k += 1
                path_ += (i,)
                if lvl < 2:
                    D_cur = dchild
        with open(os.path.join(dump, "000.seed"), "wb") as f:   # seeds of root key 0
            f.write(b"".join(s.K(lbl, (), U32(0)) for lbl in (b"xmss-sk", b"xmss-prf", b"xmss-pub")))
        print(f"wrote {k} XMSS triples to {dump}")
    return other


# ------------------------------------------------------------------- STATE --
def spent(signer):
    return sum(len(key.spent) for slot in signer.slots.values() for key in slot.keys)


def state(u):
    """`u` is a fresh root: nothing signed yet."""
    chain = Chain(u.PK)
    tx = [u.sign(CTX, U32(n)) for n in range(2)]                  # (0,0,0) and (0,0,1)
    report("STATE", "two signatures take 2 certificates and 2 message calls",
           (u.xmss_calls, u.next, spent(u)) == (4, 2, 4))
    calls = u.xmss_calls
    good = chain.accept(CTX, U32(0), sent(4, P, tx[0], 0)) == (0, 0, 0)
    good &= chain.accept(CTX, U32(1), sent(4, P, tx[1], 2)) == (0, 0, 1)
    good &= chain.accept(CTX, U32(1), sent(4, P, tx[1], 2)) == (0, 0, 1)     # sent again
    report("STATE", "cutting, sending and resending make no signing call",
           good and u.xmss_calls == calls)

    # The chain is restored to its state before both transactions. The signer is not.
    chain.certs = []
    refused = chain.accept(CTX, U32(1), sent(4, P, tx[1], 2)) is None and chain.certs == []
    replay = chain.accept(CTX, U32(0), sent(4, P, tx[0], 0)) == (0, 0, 0)   # stored bytes
    chain.certs = []
    tx.append(u.sign(CTX, U32(2)))
    fresh = chain.accept(CTX, U32(2), sent(4, P, tx[2], 0)) == (0, 0, 2)
    report("STATE", "after a chain restore the signer moves on to a fresh position",
           refused and replay and fresh and (u.xmss_calls, u.next) == (calls + 1, 3),
           "certificates resent from the cache, one new signing call")

    try:
        u.sign_at((0, 0, 1), CTX, b"another message")
        again = False
    except cylor256.Spent:
        again = (u.xmss_calls, u.next, spent(u)) == (calls + 1, 3, calls + 1)
    report("STATE", "a second signing call on a used position is refused", again)

    burned = u.reserve()                    # reserved, then the signer stops before XMSS
    after = cylor256.verify(u.PK, CTX, b"m", u.sign(CTX, b"m"))
    report("STATE", "a position reserved and then lost is never handed out again",
           (burned, after, u.next) == ((0, 0, 3), (0, 0, 4), 5) and spent(u) == u.xmss_calls)


def main():
    dump = sys.argv[sys.argv.index("--dump") + 1] if "--dump" in sys.argv else None
    layout()
    other = crypto(dump)
    state(other)
    print("\nALL CHECKS PASSED" if ok else "\nSOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
