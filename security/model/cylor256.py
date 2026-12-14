"""Candidate 256-bit profile, version 4: executable model. Not adopted.

The tree, framing and state rules of version 3 (cylor.py) with 32-byte digests.
Described in ../../docs/cylor-xmss-256.md. This module shares no code with cylor.py,
so nothing here can change a version 3 key, signature or vector.

    from cylor256 import Signer, verify

    if __name__ == "__main__":                         # key generation starts worker processes
        s = Signer(bytes(range(64)), 0x22)             # 3 layers of 2,048
        sig = s.sign(b"example", b"\x00\x00\x00\x00")  # position (0,0,0), 7,945 bytes
        assert verify(s.PK, b"example", b"\x00\x00\x00\x00", sig) == (0, 0, 0)

Written for reading and checking, not for production: secrets stay in ordinary
memory and the signing state is a counter in memory with no rollback protection.
"""
import hashlib
import hmac
import os
import struct
from concurrent.futures import ProcessPoolExecutor

# ---------------------------------------------------- what differs from v3 --
VERSION = 4
MARK = b"cylor-slot-v4"            # protocol marker and HKDF salt
N = 32                             # bytes in every digest, disclosure and XMSS seed
LEN1, LEN2, LEN = 64, 3, 67        # WOTSP-SHA2_256: digest digits, checksum digits
XMSS_OID = {10: 1, 16: 2, 20: 3}   # RFC 8391 XMSS-SHA2_{10,16,20}_256
XPK = 4 + 2 * N                    # identifier, Merkle root, PUB_SEED: 68 bytes
W = 16


def sha256(x):
    return hashlib.sha256(x).digest()


def sha3_256(x):
    return hashlib.sha3_256(x).digest()


# --------------------------------------------------------- encodings (§3) --
def U8(x):
    return x.to_bytes(1, "big")


def U32(x):
    return x.to_bytes(4, "big")


def U64(x):
    return x.to_bytes(8, "big")


def B(x):
    return U64(len(x)) + x


def F(label, *xs):
    return B(MARK) + B(label) + U32(len(xs)) + b"".join(B(x) for x in xs)


def path(P):
    return b"".join(U32(i) for i in P)


def decode_profile(p):
    """profile byte -> (depth d, positions b, XMSS height h, leaves s, keys g). As in v3."""
    d = 1 + (p >> 4)
    b = 1 << (9 + (p & 15))
    h = 20 if b >= 1 << 20 else 16 if b >= 1 << 16 else 10
    s = 1 << h
    g = -(-b // s)
    return d, b, h, s, g


def sizes(p):
    """(public key bytes, signature bytes, descriptor bytes, XMSS sig bytes)"""
    d, b, h, s, g = decode_profile(p)
    L = 4 + N + LEN * N + N * h
    D = N + XPK * g
    return 5 + N + D, 1 + d * (4 + N + L) + (d - 1) * D, D, L


# ----------------------------------------------- RFC 8391, SHA-256, n = 32 --
PAD = [i.to_bytes(N, "big") for i in range(5)]  # toByte(i, 32)
_adrs = struct.Struct(">8I").pack


def xor(a, b):
    return (int.from_bytes(a, "big") ^ int.from_bytes(b, "big")).to_bytes(len(a), "big")


class Pub:
    """Hashing under one PUB_SEED: PRF(PUB_SEED, ADRS) with the prefix absorbed once."""

    def __init__(self, seed):
        self.seed = seed
        self._prf = hashlib.sha256(PAD[3] + seed)

    def prf(self, adrs):
        h = self._prf.copy()
        h.update(adrs)
        return h.digest()

    def chain(self, x, start, steps, leaf, j):
        """RFC 8391 Algorithm 2 on WOTS+ chain j of leaf `leaf`."""
        for k in range(start, start + steps):
            key = self.prf(_adrs(0, 0, 0, 0, leaf, j, k, 0))
            bm = self.prf(_adrs(0, 0, 0, 0, leaf, j, k, 1))
            x = sha256(PAD[0] + key + xor(x, bm))
        return x

    def rand_hash(self, left, right, typ, a, height, index):
        """RFC 8391 Algorithm 7."""
        key = self.prf(_adrs(0, 0, 0, typ, a, height, index, 0))
        bm0 = self.prf(_adrs(0, 0, 0, typ, a, height, index, 1))
        bm1 = self.prf(_adrs(0, 0, 0, typ, a, height, index, 2))
        return sha256(PAD[1] + key + xor(left, bm0) + xor(right, bm1))

    def ltree(self, pk, leaf):
        """RFC 8391 Algorithm 8."""
        pk = list(pk)
        n, height = len(pk), 0
        while n > 1:
            for i in range(n // 2):
                pk[i] = self.rand_hash(pk[2 * i], pk[2 * i + 1], 1, leaf, height, i)
            if n & 1:
                pk[n // 2] = pk[n - 1]
            n = (n + 1) // 2
            height += 1
        return pk[0]

    def climb(self, node, leaf, auth):
        """RFC 8391 Algorithm 13, the Merkle part."""
        idx = leaf
        for k, sib in enumerate(auth):
            if idx & 1:
                node = self.rand_hash(sib, node, 2, 0, k, idx >> 1)
            else:
                node = self.rand_hash(node, sib, 2, 0, k, idx >> 1)
            idx >>= 1
        return node


def digits(digest):
    """Base-16 digits of the message digest followed by the 3 checksum digits."""
    d = []
    for byte in digest:
        d += [byte >> 4, byte & 15]
    c = sum(W - 1 - x for x in d)
    return d + [(c >> 8) & 15, (c >> 4) & 15, c & 15]


def h_msg(r, root, leaf, m):
    return sha256(PAD[2] + r + root + leaf.to_bytes(N, "big") + m)


def wots_sk(sk_seed, pub_seed, leaf, j):
    """xmss-reference expand_seed: prf_keygen(SK_SEED, PUB_SEED || ADRS)."""
    return sha256(PAD[4] + sk_seed + pub_seed + _adrs(0, 0, 0, 0, leaf, j, 0, 0))


def _leaves(args):
    sk_seed, pub_seed, lo, hi = args
    pub = Pub(pub_seed)
    out = []
    for q in range(lo, hi):
        pk = [pub.chain(wots_sk(sk_seed, pub_seed, q, j), 0, W - 1, q, j) for j in range(LEN)]
        out.append(pub.ltree(pk, q))
    return out


_pool = None


def _map(fn, jobs):
    global _pool
    if len(jobs) == 1:
        return [fn(jobs[0])]
    if _pool is None:
        _pool = ProcessPoolExecutor(os.cpu_count())
    return list(_pool.map(fn, jobs))


class Spent(RuntimeError):
    """A second signing call on one physical XMSS leaf. Never recoverable by retrying."""


class Xmss:
    """One single-tree XMSS-SHA2_h_256 key pair with the whole Merkle tree cached."""

    def __init__(self, sk_seed, sk_prf, pub_seed, h):
        self.sk_seed, self.sk_prf, self.h = sk_seed, sk_prf, h
        self.pub = Pub(pub_seed)
        self.spent = set()
        n = 1 << h
        step = max(1, n // (4 * (os.cpu_count() or 1)))
        jobs = [(sk_seed, pub_seed, lo, min(n, lo + step)) for lo in range(0, n, step)]
        level = [x for part in _map(_leaves, jobs) for x in part]
        self.nodes = [level]
        for k in range(h):
            level = [self.pub.rand_hash(level[2 * j], level[2 * j + 1], 2, 0, k, j)
                     for j in range(len(level) // 2)]
            self.nodes.append(level)
        self.root = level[0]
        self.public_key = U32(XMSS_OID[h]) + self.root + pub_seed

    def sign(self, leaf, m):
        """RFC 8391 Algorithm 12 on a given leaf, once. The leaf is marked before any work."""
        if leaf in self.spent:
            raise Spent(f"leaf {leaf} already signed")
        self.spent.add(leaf)
        r = sha256(PAD[3] + self.sk_prf + leaf.to_bytes(32, "big"))
        dg = digits(h_msg(r, self.root, leaf, m))
        seed = self.pub.seed
        ots = b"".join(self.pub.chain(wots_sk(self.sk_seed, seed, leaf, j), 0, dg[j], leaf, j)
                       for j in range(LEN))
        auth = b"".join(self.nodes[k][(leaf >> k) ^ 1] for k in range(self.h))
        return U32(leaf) + r + ots + auth


def xmss_verify(public_key, h, leaf, m, sig):
    """RFC 8391 Algorithm 14, with the leaf number fixed by the caller (§5 step 3)."""
    if len(public_key) != XPK or public_key[:4] != U32(XMSS_OID[h]):
        return False
    if len(sig) != 4 + N + LEN * N + h * N or sig[:4] != U32(leaf) or leaf >= 1 << h:
        return False
    root, pub = public_key[4:4 + N], Pub(public_key[4 + N:])
    r, ots, auth = sig[4:4 + N], sig[4 + N:4 + N + LEN * N], sig[4 + N + LEN * N:]
    dg = digits(h_msg(r, root, leaf, m))
    pk = [pub.chain(ots[j * N:(j + 1) * N], dg[j], W - 1 - dg[j], leaf, j) for j in range(LEN)]
    node = pub.ltree(pk, leaf)
    return pub.climb(node, leaf, [auth[k * N:(k + 1) * N] for k in range(h)]) == root


# ------------------------------------------- keys and disclosures (§4) --
def link_fn(cfg, n_inst, P):
    """Link(P, .) = SHA3-256(F("link", cfg, N, path(P), .)) with the prefix absorbed once."""
    head = F(b"link", cfg, n_inst, path(P), bytes(N))[:-N]  # everything before x
    st = hashlib.sha3_256(head)

    def link(x):
        assert len(x) == N
        h = st.copy()
        h.update(x)
        return h.digest()

    return link


class Slot:
    def __init__(self, signer, P):
        d, b, h, s, g = signer.params
        self.P = tuple(P)
        link = link_fn(signer.cfg, signer.N, P)
        z = [None] * (b + 1)
        z[b] = signer.K(b"tail", P, b"")
        for j in range(b - 1, -1, -1):
            z[j] = link(z[j + 1])
        self.z = z
        self.keys = [Xmss(signer.K(b"xmss-sk", P, U32(t)),
                          signer.K(b"xmss-prf", P, U32(t)),
                          signer.K(b"xmss-pub", P, U32(t)), h) for t in range(g)]
        self.desc = z[0] + b"".join(k.public_key for k in self.keys)


class Signer:
    def __init__(self, seed, profile):
        assert len(seed) == 64 and 0 <= profile < 256
        self.profile = profile
        self.params = decode_profile(profile)
        self.cfg = U32(VERSION) + U8(profile)
        self.prk = hmac.new(MARK, seed, hashlib.sha512).digest()           # HKDF-Extract
        self.N = self.K(b"instance", (), b"")
        self.slots, self.certs = {}, {}
        self.PK = self.cfg + self.N + self.slot(()).desc
        self.R = sha3_256(F(b"root", self.PK))
        self.next = 0              # next unused ordinal; it only ever grows
        self.xmss_calls = 0        # signing calls made, for the reservation checks

    def K(self, label, P, extra):
        """HKDF-Expand with HMAC-SHA-512, first 32 bytes of the first block."""
        info = F(label, self.cfg, path(P), extra)
        return hmac.new(self.prk, info + b"\x01", hashlib.sha512).digest()[:N]

    def slot(self, P):
        P = tuple(P)
        if P not in self.slots:
            self.slots[P] = Slot(self, P)
        return self.slots[P]

    def _xmss_sign(self, P, i, m):
        s = self.params[3]
        sig = self.slot(P).keys[i // s].sign(i % s, m)    # raises Spent on a second call
        self.xmss_calls += 1
        return sig

    def child_record(self, P, i):
        """The certificate for child slot P || i. Signed once, then resent as stored bytes."""
        key = (tuple(P), i)
        if key not in self.certs:
            r = self.slot(P).z[i + 1]
            dchild = self.slot(key[0] + (i,)).desc
            m = F(b"child", self.R, path(P), U32(i), r, dchild)
            self.certs[key] = U32(i) + r + dchild + self._xmss_sign(P, i, m)
        return self.certs[key]

    def message_input(self, P, i, context, M):
        return F(b"message", self.R, path(P), U32(i), self.slot(P).z[i + 1], context, M)

    def reserve(self):
        """Take the next position. The counter moves first: a failure afterwards burns it."""
        d, b = self.params[0], self.params[1]
        if self.next >= b ** d:
            raise RuntimeError("exhausted")
        o, self.next = self.next, self.next + 1
        return tuple((o // b ** (d - 1 - k)) % b for k in range(d))

    def sign_at(self, address, context, M):
        """Sign at an explicit address. Tests use this to reach far positions."""
        d, b = self.params[0], self.params[1]
        address = tuple(address)
        assert len(address) == d and all(0 <= i < b for i in address)
        out = U8(self.profile)
        for lvl in range(d - 1):
            out += self.child_record(address[:lvl], address[lvl])
        P, i = address[:-1], address[-1]
        r = self.slot(P).z[i + 1]
        return out + U32(i) + r + self._xmss_sign(P, i, self.message_input(P, i, context, M))

    def sign(self, context, M):
        """Sign at the next position in allocation order."""
        return self.sign_at(self.reserve(), context, M)


# ------------------------------------------------------------ verify (§5) --
def verify(PK, context, M, sig):
    """Returns the authenticated address tuple, or None. Accepts version 4 keys only."""
    if len(PK) < 5 or PK[:4] != U32(VERSION):
        return None
    profile = PK[4]
    d, b, h, s, g = decode_profile(profile)
    pk_len, sig_len, D_len, L = sizes(profile)
    if len(PK) != pk_len or len(sig) != sig_len or sig[0] != profile:
        return None
    cfg, n_inst, D = PK[:5], PK[5:5 + N], PK[5 + N:]

    def keys_ok(desc):
        return all(desc[N + XPK * t:N + XPK * t + 4] == U32(XMSS_OID[h]) for t in range(g))

    if not keys_ok(D):
        return None
    R = sha3_256(F(b"root", PK))
    P, pos = (), 1
    for lvl in range(d):
        i = int.from_bytes(sig[pos:pos + 4], "big")
        r = sig[pos + 4:pos + 4 + N]
        pos += 4 + N
        if i >= b:
            return None
        if lvl < d - 1:
            dchild = sig[pos:pos + D_len]
            pos += D_len
            if not keys_ok(dchild):
                return None
            m = F(b"child", R, path(P), U32(i), r, dchild)
        else:
            m = F(b"message", R, path(P), U32(i), r, context, M)
        xsig = sig[pos:pos + L]
        pos += L
        t = i // s
        if not xmss_verify(D[N + XPK * t:N + XPK * (t + 1)], h, i % s, m, xsig):
            return None
        link, x = link_fn(cfg, n_inst, P), r
        for _ in range(i + 1):
            x = link(x)
        if x != D[:N]:
            return None
        P += (i,)
        if lvl < d - 1:
            D = dchild
    return P if pos == len(sig) else None
