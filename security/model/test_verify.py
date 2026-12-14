"""Offline verification of real v3 signature bytes: native Lean against the Python model.

    make -C security crypto           # builds the Lean driver, then runs this file
    make -C security verify-corpus    # the same with --full

A case is (pinned key, context, message, signature). Both verifiers answer
every case. They must agree, and the answer must be the expected one: an
address, or None for `invalid`. Lean also reports how many digests it
computed, which shows where a rejected signature stopped.

The default run signs in four slots of the §9 root and flips a sample of the
signature's bytes: every byte outside the XMSS hash values and one byte of each
of those values. --full signs at every address of check.py, adds profile 0x13,
a second root and a position past 2^20, and flips one bit in every byte.
"""
import argparse
import hashlib
import itertools
import os
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

import cylor
from cylor import (F, U8, U32, XMSS_OID, Pub, Signer, decode_profile, digits, h_msg, link_fn,
                   path, sha3_512, sha512, sizes, wots_sk)

EXE = Path(__file__).resolve().parents[1] / "lean/crypto/.lake/build/bin/checkVerify"
CTX = b"example"
total = 0


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def lean(cases, env=None):
    """Lean's answer to each case: (address or None, SHA-512 calls, SHA3-512 calls)."""
    data = b"".join(f"{len(x)}\n".encode() + x for case in cases for x in case)
    result = subprocess.run([EXE, str(len(cases))], input=data, capture_output=True, env=env)
    require(result.returncode == 0, f"Lean driver failed: {result.stderr!r}")
    answers = []
    for line in result.stdout.decode().splitlines():
        verdict, sha512, sha3 = line.split(";")
        words = verdict.split()
        address = tuple(map(int, words[1:])) if words[0] == "valid" else None
        require(words[0] == "valid" or words == ["invalid"], f"unexpected verdict {line!r}")
        answers.append((address, int(sha512), int(sha3)))
    require(len(answers) == len(cases), "Lean answered a different number of cases")
    return answers


def check(title, cases, expected, detail=""):
    """Run every case through both verifiers. Returns Lean's digest counts."""
    global total
    answers = lean(cases)
    for n, (case, want, (got, _, _)) in enumerate(zip(cases, expected, answers, strict=True)):
        model = cylor.verify(*case)
        require(model == want, f"{title}, case {n}: Python gave {model}, expected {want}")
        require(got == want, f"{title}, case {n}: Lean gave {got}, expected {want}")
    total += len(cases)
    print(f"PASS  {title}  {len(cases)} cases" + (", " + detail if detail else ""), flush=True)
    return [counts[1:] for counts in answers]


def rejected(title, cases, detail=""):
    return check(title, cases, [None] * len(cases), detail)


def split(profile, sig):
    """Detached signature -> its records, without the profile byte."""
    d = decode_profile(profile)[0]
    _, _, D, L = sizes(profile)
    records, pos = [], 1
    for level in range(d):
        n = 68 + L + (D if level < d - 1 else 0)
        records.append(sig[pos:pos + n])
        pos += n
    require(pos == len(sig), "signature length")
    return records


def work(key, context, message, sig):
    """Digests §5 needs to accept this signature: (SHA-512 calls, SHA3-512 calls).

    One XMSS verification hashes the message once, finishes 131 WOTS+ chains at
    three calls a step, joins 130 L-tree pairs and h Merkle pairs at four calls
    each. The chains add one link per position up to the claimed one, and R
    takes one more SHA3-512 call.
    """
    profile = key[4]
    d, _, h, s, _ = decode_profile(profile)
    _, _, D_len, _ = sizes(profile)
    R = sha3_512(F(b"root", key))
    D, P, sha512 = key[69:], (), 0
    for level, record in enumerate(split(profile, sig)):
        i, r = int.from_bytes(record[:4], "big"), record[4:68]
        if level < d - 1:
            child, xsig = record[68:68 + D_len], record[68 + D_len:]
            signed = F(b"child", R, path(P), U32(i), r, child)
        else:
            xsig = record[68:]
            signed = F(b"message", R, path(P), U32(i), r, context, message)
        t = i // s
        root = D[68 + 132 * t:132 + 132 * t]
        steps = sum(15 - x for x in digits(h_msg(xsig[4:68], root, i % s, signed)))
        sha512 += 1 + 3 * steps + 4 * 130 + 4 * h
        P += (i,)
        if level < d - 1:
            D = child
    return sha512, 1 + sum(i + 1 for i in P)


def replace(data, offset, new):
    return data[:offset] + new + data[offset + len(new):]


def flip(data, offset, bit=0):
    return replace(data, offset, bytes([data[offset] ^ (1 << bit)]))


# One flipped bit in every byte. Each worker asks both verifiers.
_job = {}


def _init(case):
    _job["case"] = case


def _flip_signature(positions):
    key, context, message, sig = _job["case"]
    cases = [(key, context, message, flip(sig, pos, pos % 8)) for pos in positions]
    return [pos for pos, case, answer in zip(positions, cases, lean(cases))
            if answer[0] is not None or cylor.verify(*case) is not None]


def published(s, sig0):
    require(s.R.hex() ==
            "cd9ceb68e2a839f9cca3ec35cf6e53bcef0ccc9d59322c782f7c799091ab74fd"
            "858a7239bff12ec1d77da488c98f73f9548dc508b8e8ce40a1c1fe140e1764a4", "vector: R")
    require(hashlib.sha512(sig0).hexdigest() ==
            "3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011a"
            "fd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999", "vector: signature")
    require((len(s.PK), len(sig0)) == (397, 28137), "vector: sizes")
    case = (s.PK, CTX, U32(0), sig0)
    counts, = check("published §9 vector verifies at (0,0,0)", [case], [(0, 0, 0)])
    require(counts == work(*case) and counts[1] == 4, f"vector: digest calls {counts}")


def honest(s, sig0, full):
    """The model's corpus: the addresses and profiles check.py signs."""
    signed = {(0, 0, 0): (CTX, U32(0), sig0)}
    far = [(1, 0, 5), (2047, 2047, 2047)] if full else []
    for n, address in enumerate([(0, 0, 1), (0, 0, 8), (0, 0, 9), (0, 0, 1023), (0, 0, 1024),
                                 (0, 0, 2047), (0, 1, 0), (0, 1, 3)] + far, 1):
        signed[address] = (CTX, U32(n), s.sign_at(address, CTX, U32(n)))
    # Lengths of zero, and past 2^16, at two more positions of the first bottom slot.
    signed[(0, 0, 2)] = (b"", b"", s.sign_at((0, 0, 2), b"", b""))
    long = bytes(range(256)) * 274
    signed[(0, 0, 3)] = (CTX * 1000, long, s.sign_at((0, 0, 3), CTX * 1000, long))
    cases = [(s.PK, c, m, sig) for c, m, sig in signed.values()]
    addresses = list(signed)

    counts = check("honest signatures of profile 0x22 verify at their addresses", cases, addresses,
                   "block boundary 1023/1024, next slot" + (", last position" if full else ""))
    require(counts == [work(*case) for case in cases], "digest calls of an honest signature")
    require(counts[addresses.index((0, 0, 2047))][1] == 1 + 1 + 1 + 2048, "links at 2047")

    # Receipts arrive latest first, with gaps, one of them twice. Then each alone.
    order = list(range(len(cases)))[::-1] + [3]
    check("receipts out of order, with gaps and a repeat, in one process",
          [cases[n] for n in order], [addresses[n] for n in order])
    for case, address in zip(cases, addresses):
        require(lean([case])[0][0] == address, "a receipt verified alone")
    print(f"PASS  each receipt alone in a fresh process  {len(cases)} cases", flush=True)

    others = {}
    wide = [(0x13, [(0, 0), (1, 4095), (4095, 1024)])] if full else []
    for profile, positions in [(0x00, [(0,), (511,)])] + wide:
        t = Signer(bytes(range(64)), profile)
        batch = [(t.PK, CTX, b"m", t.sign_at(a, CTX, b"m")) for a in positions]
        d, b, _, _, g = decode_profile(profile)
        counts = check(f"honest signatures of profile 0x{profile:02x}", batch, positions,
                       f"{d} layer(s) of {b}, {g} key(s) per slot")
        require(counts == [work(*case) for case in batch], "digest calls of an honest signature")
        others[profile] = (t, batch)
    return signed, others


def wrong_inputs(s, signed):
    key = s.PK
    _, m0, sig0 = signed[(0, 0, 0)]
    contexts = [b"exampld", b"", b"exampl", CTX + b"\0", CTX.upper(), m0]
    counts = rejected("wrong context", [(key, c, m0, sig0) for c in contexts])
    # Both certificates pass. The message record fails XMSS, so its chain is never walked.
    require(all(sha3 == 3 for _, sha3 in counts), f"wrong context: SHA3-512 calls {counts}")
    rejected("wrong message", [(key, CTX, m, sig0) for m in (U32(1), b"", m0 + b"\0", CTX)])
    rejected("same bytes split differently between context and message",
             [(key, CTX + m0[:1], m0[1:], sig0), (key, CTX[:-1], CTX[-1:] + m0, sig0),
              (key, b"", CTX + m0, sig0), (key, CTX + m0, b"", sig0)])
    _, m9, sig9 = signed[(0, 0, 9)]
    rejected("message of another position", [(key, CTX, m9, sig0), (key, CTX, m0, sig9)])


def profiles(s, sig0, others):
    key, m0 = s.PK, U32(0)
    swaps = [q for q in range(256) if q != 0x22]
    counts = rejected("255 other profile bytes in the signature",
                      [(key, CTX, m0, U8(q) + sig0[1:]) for q in swaps])
    counts += rejected("255 other profile bytes in the pinned key",
                       [(replace(key, 4, U8(q)), CTX, m0, sig0) for q in swaps])
    counts += rejected("255 other profile bytes in both",
                       [(replace(key, 4, U8(q)), CTX, m0, U8(q) + sig0[1:]) for q in swaps])
    require(set(counts) == {(0, 0)}, "a profile mismatch reached a digest")

    # 512 and 1,024 positions share every length. Only R and the links tell them apart.
    t, batch = others[0x00]
    cases = [(replace(k, 4, U8(1)), c, m, U8(1) + sig[1:]) for k, c, m, sig in batch]
    counts = rejected("profile 0x00 key and signature relabelled as 0x01", cases,
                      "all lengths fit")
    require(all(sha3 == 1 and sha512 > 0 for sha512, sha3 in counts),
            "the relabelled signature should parse and fail XMSS at the root")


def lengths(s, sig0):
    key, m0 = s.PK, U32(0)
    records = split(0x22, sig0)
    bad = [b"", sig0[:1], sig0[:-1], sig0 + b"\0", sig0[1:], sig0 + sig0,
           U8(0x22) + records[0] + records[2], U8(0x22) + records[1] + records[2],
           U8(0x22) + records[0] + records[1], sig0 + records[2], U8(0x22) + records[2]]
    counts = rejected("signature of a wrong length", [(key, CTX, m0, sig) for sig in bad],
                      "truncated, extended, missing and extra records")
    keys = [b"", key[:4], key[:5], key[:-1], key + b"\0", key[:-132], key + key[-132:],
            replace(key, 0, U32(2)), replace(key, 0, U32(4)), replace(key, 0, bytes([3, 0, 0, 0]))]
    counts += rejected("pinned key of a wrong length or version",
                       [(k, CTX, m0, sig0) for k in keys])
    require(set(counts) == {(0, 0)}, "a length or version mismatch reached a digest")


def fields(s, signed, narrow):
    key = s.PK
    _, _, D, L = sizes(0x22)
    _, m8, sig8 = signed[(0, 0, 8)]
    sig9 = signed[(0, 0, 9)][2]
    root, middle, bottom = (1 + n * (68 + D + L) for n in range(3))  # record offsets

    def leaf(record):  # offset of the XMSS leaf number in a record
        return record + 68 + (D if record != bottom else 0)

    # The digit and the XMSS leaf number are separate fields. They must agree.
    layout = [replace(sig8, bottom, U32(9)), replace(sig8, leaf(bottom), U32(9)),
              replace(sig8, root, U32(1)), replace(sig8, leaf(root), U32(1)),
              replace(sig8, bottom, U32(2048)), replace(sig8, bottom, U32(2**32 - 1)),
              replace(sig8, root, U32(2048)), replace(sig8, middle, U32(2**24))]
    counts = rejected("digit against leaf number, digit out of range",
                      [(key, CTX, m8, sig) for sig in layout])
    require(set(counts) == {(0, 0)}, "a position mismatch reached a digest")

    def both(sig, record, i):
        return replace(replace(sig, record, U32(i)), leaf(record), U32(i % 1024))

    moved = [both(sig8, bottom, 9), both(sig8, bottom, 8 + 1024), both(sig8, middle, 1),
             both(sig8, root, 1024), replace(sig8, bottom + 4, sig9[bottom + 4:bottom + 68])]
    rejected("digit and leaf number changed together, key of the other block, "
             "disclosure of the next position", [(key, CTX, m8, sig) for sig in moved])

    # Every XMSS identifier inside a descriptor: height 16, height 20, zero.
    oids = [offset + 64 + 132 * t for offset in (root + 68, middle + 68) for t in (0, 1)]
    counts = rejected("XMSS identifier in an embedded descriptor",
                      [(key, CTX, m8, replace(sig8, o, U32(x))) for o in oids for x in (5, 6, 0)])
    counts += rejected("XMSS identifier in the pinned root descriptor",
                       [(replace(key, 69 + 64 + 132 * t, U32(x)), CTX, m8, sig8)
                        for t in (0, 1) for x in (5, 6, 0)])
    require(set(counts) == {(0, 0)}, "a wrong XMSS identifier reached a digest")

    # A descriptor the signer really issued, for another slot.
    other = split(0x22, signed[(0, 1, 0)][2])[1][68:68 + D]
    counts = rejected("descriptor of slot (0,1) inside the certificate of slot (0,0)",
                      [(key, CTX, m8, replace(sig8, middle + 68, other))])
    require(counts[0][1] == 2, "the middle certificate should fail XMSS after the root passed")

    # Records signed with the real keys, each wrong in one field the verifier must catch.
    R, slot, parent = s.R, s.slot((0, 0)), s.slot((0,))
    head = sig8[:bottom]

    def last(i, r, leaf=None, block=None, label=b"message", rest=(CTX, b"m")):
        """A bottom record at digit i. The real key signs F(label, R, path, i, r, *rest)."""
        signed_input = F(label, R, path((0, 0)), U32(i), r, *rest)
        xmss = slot.keys[i // 1024 if block is None else block]
        return head + U32(i) + r + xmss.sign(i % 1024 if leaf is None else leaf, signed_input)

    check("a record signed for this test with the real key",
          [(key, CTX, b"m", last(40, slot.z[41]))], [(0, 0, 40)])
    wrong = [last(41, slot.z[41]), last(41, slot.z[43]), last(41, bytes(64)),
             last(41, parent.z[42])]
    counts = rejected("valid XMSS signature on a wrong disclosure",
                      [(key, CTX, b"m", sig) for sig in wrong],
                      "earlier, later, zero, parent chain")
    # XMSS passes at all three levels, then the bottom chain is walked in full and misses.
    require(all(sha3 == 1 + 1 + 1 + 42 for _, sha3 in counts), f"chain work {counts}")

    counts = rejected("valid XMSS signature at another leaf, and under the other block's key",
                      [(key, CTX, b"m", last(41, slot.z[42], leaf=40)),
                       (key, CTX, b"m", last(41, slot.z[42], block=1))])
    require(counts[0] == (0, 0) and counts[1][1] == 3, f"leaf and key selection {counts}")

    # The record type is signed. A key that signed one type cannot vouch for the other.
    next_slot = s.slot((0, 1)).desc
    as_message = last(50, slot.z[51], label=b"child", rest=(next_slot,))
    child_input = F(b"child", R, path((0, 0)), U32(50), slot.z[51], next_slot)
    r3 = parent.z[4]
    as_child = parent.keys[0].sign(3, F(b"message", R, path((0,)), U32(3), r3, CTX, next_slot))
    records = split(0x22, sig8)
    counts = rejected("real key on a child input offered as a message, and the reverse",
                      [(key, CTX, m, as_message) for m in (b"m", next_slot, child_input)] +
                      [(key, CTX, m8, U8(0x22) + records[0] + U32(3) + r3 + next_slot + as_child
                        + records[2])])
    require([sha3 for _, sha3 in counts] == [3, 3, 3, 2], f"record types {counts}")

    # A certificate for slot (0,1) from the real parent key. With the disclosure of
    # position 0 in place of position 1, XMSS passes and the parent chain misses.
    _, m, sig = signed[(0, 1, 0)]
    records = split(0x22, sig)

    def certified(r):
        xmss = parent.keys[0].sign(1, F(b"child", R, path((0,)), U32(1), r, next_slot))
        return U8(0x22) + records[0] + U32(1) + r + next_slot + xmss + records[2]

    check("a certificate signed again by the real parent key",
          [(key, CTX, m, certified(parent.z[2]))], [(0, 1, 0)])
    counts = rejected("valid XMSS signature on a certificate with a wrong disclosure",
                      [(key, CTX, m, certified(parent.z[1]))])
    require(counts[0][1] == 1 + 1 + 2, f"chain work on a certificate {counts}")

    # Position 512 of a 512-position slot. The leaf exists in the 1,024-leaf tree.
    t, r = narrow, bytes(64)
    x = t.slot(()).keys[0].sign(512, F(b"message", t.R, b"", U32(512), r, CTX, b"m"))
    counts = rejected("position 512 of a 512-position slot, signed with the real key",
                      [(t.PK, CTX, b"m", U8(0) + U32(512) + r + x)])
    require(counts == [(0, 0)], "an out-of-range position reached a digest")


def single_path(profile, address, context=CTX, message=b"m"):
    """A key and a signature of any profile, without building a tree.

    Every level has one WOTS+ key, at the leaf that signs, and made-up sibling
    digests, as in test_xmss.py. The other keys of a descriptor are made up
    too. Each endpoint is the disclosure hashed forward.
    """
    d, _, h, s, g = decode_profile(profile)
    cfg, instance = U32(3) + U8(profile), sha512(b"instance")
    levels = []
    for level, i in enumerate(address):
        tag = U8(profile) + U8(level)
        sk, seed, leaf = sha512(b"sk" + tag), sha512(b"pub" + tag), i % s
        pub = Pub(seed)
        starts = [wots_sk(sk, seed, leaf, j) for j in range(131)]
        node = pub.ltree([pub.chain(x, 0, 15, leaf, j) for j, x in enumerate(starts)], leaf)
        auth = [sha512(b"sibling" + tag + U8(k)) for k in range(h)]
        root = pub.climb(node, leaf, auth)
        keys = [U32(XMSS_OID[h]) + (root + seed if t == i // s else sha512(tag + U8(t)) * 2)
                for t in range(g)]
        r = sha512(b"disclosure" + tag)
        link, x = link_fn(cfg, instance, address[:level]), r
        for _ in range(i + 1):
            x = link(x)

        def sign(signed, pub=pub, starts=starts, root=root, leaf=leaf, auth=auth, tag=tag):
            rand = sha512(b"randomizer" + tag)
            ds = digits(h_msg(rand, root, leaf, signed))
            ots = b"".join(pub.chain(x, 0, ds[j], leaf, j) for j, x in enumerate(starts))
            return U32(leaf) + rand + ots + b"".join(auth)

        levels.append((x + b"".join(keys), r, sign))
    key = cfg + instance + levels[0][0]
    R, sig = sha3_512(F(b"root", key)), U8(profile)
    for level, i in enumerate(address):
        _, r, sign = levels[level]
        P = address[:level]
        if level < d - 1:
            child = levels[level + 1][0]
            sig += U32(i) + r + child + sign(F(b"child", R, path(P), U32(i), r, child))
        else:
            sig += U32(i) + r + sign(F(b"message", R, path(P), U32(i), r, context, message))
    require((len(key), len(sig)) == sizes(profile)[:2], "single-path sizes")
    return key, context, message, sig


def tall(full):
    """XMSS heights 16 and 20, one and two keys per slot, one and two layers."""
    plans = [(0x07, (5,)), (0x07, (65535,)), (0x08, (65536 + 7,)), (0x17, (3, 65535)),
             (0x0B, (9,)), (0x1B, (2, 4))] + ([(0x0C, ((1 << 20) + 9,))] if full else [])
    cases = [single_path(profile, address) for profile, address in plans]
    counts = check("single-path signatures at XMSS heights 16 and 20", cases,
                   [address for _, address in plans],
                   "profiles " + ", ".join(sorted({f"0x{p:02x}" for p, _ in plans})))
    require(counts == [work(*case) for case in cases], "digest calls at heights 16 and 20")
    bad = []
    for (profile, _), (key, context, message, sig) in zip(plans, cases):
        L = sizes(profile)[3]
        bad += [(key, context, message, flip(sig, len(sig) - 1)),      # last sibling
                (key, context, message, flip(sig, len(sig) - L + 3)),  # leaf number
                (key, context, message, flip(sig, len(sig) - L - 1)),  # disclosure
                (flip(key, 69 + 64 + 3), context, message, sig),       # XMSS identifier
                (key, context + b"x", message, sig)]
    rejected("the same signatures with one field changed", bad)


def roots(s, sig0, full):
    m0 = U32(0)
    spoof = s.PK[:5] + bytes(64) + s.PK[69:]
    cases = [(spoof, CTX, m0, sig0)]
    if full:
        other = Signer(bytes(range(1, 65)), 0x22)
        cases += [(other.PK, CTX, m0, sig0), (s.PK[:5] + other.PK[5:69] + s.PK[69:], CTX, m0, sig0)]
    counts = rejected("own root with another instance value" + (", another root" if full else ""),
                      cases)
    require(all(sha3 == 1 for _, sha3 in counts), "a foreign root should fail at the root record")
    cases = [(flip(s.PK, pos, pos % 8), CTX, m0, sig0) for pos in range(len(s.PK))]
    rejected("one flipped bit in each byte of the pinned key", cases)


def splices(s, signed):
    """Records cut from released signatures and glued in every combination."""
    picks = [a for a in [(0, 0, 0), (0, 0, 8), (0, 1, 3), (1, 0, 5)] if a in signed]
    records = [split(0x22, signed[a][2]) for a in picks]
    released = {signed[a][2]: a for a in picks}
    cases, expected = [], []
    for pick in itertools.product(range(len(picks)), repeat=3):
        glued = U8(0x22) + b"".join(records[pick[level]][level] for level in range(3))
        for a in picks:
            cases.append((s.PK, CTX, signed[a][1], glued))
            expected.append(a if released.get(glued) == a else None)
    check(f"records glued from {len(picks)} signatures verify only as a released signature",
          cases, expected, f"{sum(e is not None for e in expected)} accepted")

    _, _, D, _ = sizes(0x22)
    r0, r1, r2 = records[0]
    as_message = U8(0x22) + r0 + r1 + r1[:68] + r1[68 + D:]
    swapped = U8(0x22) + r1 + r0 + r2
    m0 = signed[(0, 0, 0)][1]
    rejected("certificate offered as a message record, certificates in the wrong order",
             [(s.PK, CTX, m0, as_message), (s.PK, CTX, r1[68:68 + D], as_message),
              (s.PK, CTX, m0, swapped)])


def sample(profile, sig):
    """Every byte outside the XMSS hash values, and one byte of each of those values."""
    d = decode_profile(profile)[0]
    _, _, D, L = sizes(profile)
    positions, pos = [0], 1
    for level in range(d):
        head = 68 + (D if level < d - 1 else 0) + 68  # digit, disclosure, descriptor, leaf, r
        positions += range(pos, pos + head)
        positions += [pos + head + 64 * k + 7 * k % 64 for k in range((L - 68) // 64)]
        pos += head + L - 68
    require(pos == len(sig), "signature length")
    return positions


def flips(s, sig0, full):
    global total
    case = (s.PK, CTX, U32(0), sig0)
    positions = list(range(len(sig0))) if full else sample(0x22, sig0)
    chunks = [positions[lo:lo + 128] for lo in range(0, len(positions), 128)]
    with ProcessPoolExecutor(os.cpu_count(), initializer=_init, initargs=(case,)) as pool:
        accepted = [pos for part in pool.map(_flip_signature, chunks) for pos in part]
    require(not accepted, f"flipped signature accepted at {accepted[:5]}")
    total += len(positions)
    print(f"PASS  one flipped bit in {'each byte' if full else 'a sample of the bytes'} "
          f"of the signature  {len(positions)} cases", flush=True)


def early_exit(s, signed):
    """XMSS runs before the chain: a forged record costs no link at its own level."""
    _, _, D, L = sizes(0x22)
    root, middle, bottom = (1 + n * (68 + D + L) for n in range(3))
    wots = [root + 68 + D + 68, middle + 68 + D + 68, bottom + 68 + 68]  # first chain value
    for address in [a for a in [(0, 0, 2047), (2047, 2047, 2047)] if a in signed]:
        _, m, sig = signed[address]
        counts = rejected(f"position {address} with one bad XMSS signature at each level",
                          [(s.PK, CTX, m, flip(sig, offset)) for offset in wots])
        links = [sha3 - 1 for _, sha3 in counts]
        spent = [sum(i + 1 for i in address[:level]) for level in range(3)]
        require(links == spent, f"links before the rejection: {links}, expected {spent}")
        print(f"PASS  links spent before each rejection: {spent} of "
              f"{sum(i + 1 for i in address)}", flush=True)


def provider(s, sig0):
    """Without a digest provider, a well-formed case is an error and never a verdict."""
    with TemporaryDirectory() as tmp:
        config = Path(tmp) / "null.cnf"
        config.write_text("openssl_conf = init\n[init]\nproviders = providers\n"
                          "[providers]\nnull = no_digests\n[no_digests]\nactivate = 1\n")
        env = dict(os.environ, OPENSSL_CONF=str(config))
        data = b"".join(f"{len(x)}\n".encode() + x for x in (s.PK, CTX, U32(0), sig0))
        failed = subprocess.run([EXE, "1"], input=data, capture_output=True, env=env)
        require(failed.returncode != 0 and not failed.stdout
                and b"OpenSSL digest failed" in failed.stderr, f"provider failure: {failed}")
        require(lean([(s.PK, CTX, U32(0), sig0[:-1])], env=env) == [(None, 0, 0)],
                "a malformed signature needs no digest")
    print("PASS  a failing digest provider is an error; a malformed signature is still invalid",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--full", action="store_true",
                        help="sign the whole check.py corpus and flip every signature byte")
    full = parser.parse_args().full
    s = Signer(bytes(range(64)), 0x22)
    sig0 = s.sign(CTX, U32(0))
    published(s, sig0)
    signed, others = honest(s, sig0, full)
    wrong_inputs(s, signed)
    profiles(s, sig0, others)
    lengths(s, sig0)
    fields(s, signed, others[0x00][0])
    tall(full)
    roots(s, sig0, full)
    splices(s, signed)
    early_exit(s, signed)
    provider(s, sig0)
    flips(s, sig0, full)
    print(f"\nLean and Python agreed on {total} verification cases")


if __name__ == "__main__":
    sys.exit(main())
