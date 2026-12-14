"""The chain transport: native Lean against the Python model, one payload at a time.

    make -C security crypto     # builds the Lean driver, then runs this file
    make -C security compact    # the same with --full

    chain = Chain(lean, signer.PK)            # one root, in Lean and in chain.Root
    chain.send(first, 0)                      # the detached signature: 28,137 bytes
    chain.send(second, 2)                     # both certificates left out: 9,160 bytes
    chain.send(rolled, 2, ok=False)           # the chain holds the certificate of another slot
    chain.send(rolled, 1)                     # the same signature, cut longer: 18,648 bytes

Every `send` goes to both sides. They must give the expected address or refuse. An
accepted payload must rebuild the signer's detached signature byte for byte on both
sides, at the digest count of an offline verification. After every step the two states
must be equal, and after a refusal the state must be the one before it. A reader's
history goes through Lean's own `replay` in one call, and through the model's. One digest
call at a time is made to fail in Lean: the step or the replay is then an error, with no
verdict, and the stored state is the one before.

The default run uses the model's signer on two levels of 512, and `Sparse`, a signer
that builds no tree, for profile 0x22 and the other shapes. --full repeats the 0x22
scenarios with the model's signer on the published root, adds a second root from the
model, flips more bytes, replays a million transactions in one call and prints the
observed cost.
"""
import argparse
import hashlib
import os
import subprocess
import sys
import time
from collections import namedtuple
from pathlib import Path
from tempfile import TemporaryDirectory

import chain as model
import compact
import cylor
import cylor256
from cylor import (F, U8, U32, XMSS_OID, Pub, Signer, decode_profile, digits, h_msg, link_fn,
                   path, sha3_512, sha512, wots_sk)
from test_verify import flip, require, work

EXE = Path(__file__).resolve().parents[1] / "lean/crypto/.lake/build/bin/checkCompact"
CTX = b"example"
PUBLISHED = ("3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011a"
             "fd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999")
# One bottom slot, its neighbour, the last slot under the first root position, the first
# under the second, and the last of all.
STORY = [(0, 0, i) for i in (0, 1, 2, 3, 8, 9, 10, 1023, 1024, 2047)] + [
    (0, 1, 0), (0, 1, 3), (0, 1, 4), (0, 2047, 5), (0, 2047, 2047), (1, 0, 0), (1, 0, 1),
    (2047, 2047, 2047)]
steps = replayed = 0

Doc = namedtuple("Doc", "context message signature address")


def passed(title, detail=""):
    print(f"PASS  {title}" + (f"  {detail}" if detail else ""), flush=True)


# ------------------------------------------------------------ a signer without trees --
class SparseTree:
    """One XMSS key with real WOTS+ keys at the leaves that sign. Every subtree
    without such a leaf is a made-up digest, so the cost is one WOTS+ key per leaf."""

    def __init__(self, name, h, leaves):
        self.name, self.h, self.leaves, self.memo = name, h, leaves, {}
        self.sk, seed = sha512(b"sk" + name), sha512(b"pub" + name)
        self.pub = Pub(seed)
        self.root = self.node(h, 0)
        self.public_key = U32(XMSS_OID[h]) + self.root + seed

    def starts(self, q):
        return [wots_sk(self.sk, self.pub.seed, q, j) for j in range(131)]

    def node(self, k, j):
        if (k, j) not in self.memo:
            if not any(q >> k == j for q in self.leaves):
                value = sha512(b"node" + self.name + U32(k) + U32(j))
            elif k == 0:
                value = self.pub.ltree([self.pub.chain(x, 0, 15, j, n)
                                        for n, x in enumerate(self.starts(j))], j)
            else:
                value = self.pub.rand_hash(self.node(k - 1, 2 * j), self.node(k - 1, 2 * j + 1),
                                           2, 0, k - 1, j)
            self.memo[k, j] = value
        return self.memo[k, j]

    def sign(self, q, m):
        assert q in self.leaves
        r = sha512(b"randomizer" + self.name + U32(q))
        ds = digits(h_msg(r, self.root, q, m))
        ots = b"".join(self.pub.chain(x, 0, ds[n], q, n) for n, x in enumerate(self.starts(q)))
        return U32(q) + r + ots + b"".join(self.node(k, (q >> k) ^ 1) for k in range(self.h))


class SparseSlot:
    def __init__(self, root, P):
        _, b, h, s, g = root.params
        name, link = root.tag + path(P), link_fn(root.cfg, root.N, P)
        self.z = [None] * b + [sha512(b"tail" + name)]
        for j in range(b - 1, -1, -1):
            self.z[j] = link(self.z[j + 1])
        used = root.plan.get(P, ())
        self.keys = [SparseTree(name + U32(t), h, {i % s for i in used if i // s == t})
                     for t in range(g)]
        self.desc = self.z[0] + b"".join(k.public_key for k in self.keys)


class Sparse(Signer):
    """A v3 root that signs at the listed addresses and nowhere else. The records are
    assembled by the model's own `sign_at`. Only the keys under them are cheaper."""

    def __init__(self, profile, addresses, tag=b"a"):
        self.profile, self.params, self.tag = profile, decode_profile(profile), tag
        self.cfg, self.N = U32(3) + U8(profile), sha512(b"instance" + tag)
        self.plan = {}
        for address in addresses:
            for level, i in enumerate(address):
                self.plan.setdefault(tuple(address[:level]), set()).add(i)
        self.slots, self.certs, self.used = {}, {}, set()
        self.PK = self.cfg + self.N + self.slot(()).desc
        self.R = sha3_512(F(b"root", self.PK))

    def slot(self, P):
        P = tuple(P)
        if P not in self.slots:
            self.slots[P] = SparseSlot(self, P)
        return self.slots[P]


class Docs:
    """Each address is signed once. The same detached signature is then cut many ways."""

    def __init__(self, signer):
        self.signer, self.made = signer, {}

    def __call__(self, *address, context=CTX, message=None):
        if address not in self.made:
            message = U32(sum(address)) if message is None else message
            signature = self.signer.sign_at(address, context, message)
            require(cylor.verify(self.signer.PK, context, message, signature) == address,
                    f"the signer's own signature at {address}")
            self.made[address] = Doc(context, message, signature, address)
        return self.made[address]


# ------------------------------------------------------------------- the two sides --
class Lean:
    """The native driver. It keeps named states and answers one command at a time."""

    def __init__(self):
        self.proc = subprocess.Popen([EXE], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.names = 0

    def fresh(self):
        self.names += 1
        return f"s{self.names}"

    def tell(self, command, *fields):
        data = command.encode() + b"\n" + b"".join(f"{len(x)}\n".encode() + x for x in fields)
        self.proc.stdin.write(data)
        self.proc.stdin.flush()

    def line(self, command):
        line = self.proc.stdout.readline().decode().strip()
        require(line, f"the Lean driver stopped at {command!r}")
        return line

    def ask(self, command, *fields):
        self.tell(command, *fields)
        return self.line(command)

    def raw(self, n):
        data = self.proc.stdout.read(n)
        require(len(data) == n, "short answer from the Lean driver")
        return data

    def root(self, name, key):
        require(self.ask(f"root {name}", key) == "ok", "root")

    def load(self, name, key, held):
        require(self.ask(f"load {name} {len(held)}", key, *held) == "ok", "load")

    def copy(self, source, target):
        require(self.ask(f"copy {source} {target}") == "ok", "copy")

    def step(self, name, context, message, payload, fail=None):
        """(address or None, SHA-512 calls, SHA3-512 calls, rebuilt signature or None).
        With `fail`, digest call number `fail` of this step fails. If the step reaches it,
        "error" stands in place of the address, with the calls answered before."""
        command = f"step {name}" if fail is None else f"step {name} {fail}"
        words = self.ask(command, context, message, payload).split(";")
        if words[0] == "error":
            require(fail is not None and len(words) == 4
                    and words[3] == f"digest call {fail} failed", f"unexpected answer {words}")
            return "error", int(words[1]), int(words[2]), None
        verdict = words[0].split()
        if verdict == ["invalid"]:
            return None, int(words[1]), int(words[2]), None
        require(verdict[0] == "valid" and len(words) == 4, f"unexpected answer {words}")
        return tuple(map(int, verdict[1:])), int(words[1]), int(words[2]), self.raw(int(words[3]))

    def replay(self, name, history, fail=None):
        """Lean's `replay` over (context, message, payload) triples, in one call: an
        (address, rebuilt signature) or None for each. The named state moves to the end.
        With `fail`, digest call number `fail` of the whole replay fails. If the replay
        reaches it, the answer is "error" and the named state stays."""
        command = f"replay {name} {len(history)}" + ("" if fail is None else f" {fail}")
        self.tell(command, *[x for transaction in history for x in transaction])
        answers = []
        for _ in history:
            words = self.line(command).split(";")
            if words[0] == "error":
                require(fail is not None and not answers
                        and words[1:] == [f"digest call {fail} failed"], f"unexpected {words}")
                return "error"
            if words == ["invalid"]:
                answers.append(None)
            else:
                require(words[0].startswith("valid") and len(words) == 2, f"unexpected {words}")
                answers.append((tuple(map(int, words[0].split()[1:])), self.raw(int(words[1]))))
        return answers

    def dump(self, name):
        """(key, held certificates, held path)"""
        lengths, digits_ = self.ask(f"dump {name}").split(";")
        parts = [self.raw(int(n)) for n in lengths.split()]
        return parts[0], parts[1:], tuple(map(int, digits_.split()))

    def time(self, name, rounds, context, message, payload):
        """Seconds per step, from `rounds` steps against one state in one process."""
        valid, nanos = self.ask(f"time {name} {rounds}", context, message, payload).split(";")
        require(int(valid) == rounds, "a timed step was refused")
        return int(nanos) / rounds / 1e9

    def close(self):
        # Not the end of input: where Python forks its workers (3.13 and older on Linux),
        # the signer's pool holds a copy of this pipe and the driver would wait for ever.
        self.tell("quit")
        self.proc.stdin.close()
        require(self.proc.wait(60) == 0, "the Lean driver failed")


class Chain:
    """One root's chain state, in the Lean driver and in `chain.Root`, kept in step."""

    def __init__(self, lean, key, held=()):
        self.lean, self.name, self.model, self.log = lean, lean.fresh(), model.Root(key, held), []
        if held:
            lean.load(self.name, key, list(held))
        else:
            lean.root(self.name, key)

    def fork(self):
        """The state as a value: what a node keeps for a block it may return to."""
        other = Chain.__new__(Chain)
        other.lean, other.name, other.log = self.lean, self.lean.fresh(), list(self.log)
        other.model = model.Root(self.model.PK, self.model.held)
        self.lean.copy(self.name, other.name)
        return other

    def step(self, context, message, payload, want, signature=None):
        """One payload to both sides. Returns Lean's digest counts."""
        global steps
        before = list(self.model.held)
        address, sha512_calls, sha3_calls, rebuilt = self.lean.step(self.name, context, message,
                                                                   payload)
        answer = self.model.step(context, message, payload)
        require((answer[0] if answer else None) == want, f"Python gave {answer and answer[0]}, "
                f"expected {want}, for {len(payload)} bytes")
        require(address == want, f"Lean gave {address}, expected {want}, for {len(payload)} bytes")
        if want is None:
            require(self.model.held == before, "a refused payload changed the Python state")
        else:
            require(rebuilt == answer[1], "Lean and Python rebuilt different bytes")
            require(signature is None or rebuilt == signature,
                    "the rebuilt bytes are not the signer's detached signature")
        key, held, digits_ = self.lean.dump(self.name)
        require((key, held) == (self.model.PK, self.model.held), "Lean and Python states differ")
        require(digits_ == self.model.path(), "Lean and Python read different paths")
        self.log.append((context, message, payload, want, list(held)))
        steps += 1
        return sha512_calls, sha3_calls

    def send(self, doc, k, ok=True):
        """The signer's detached signature without its first k certificates."""
        payload = model.cut(self.model.PK, doc.signature, k)
        counts = self.step(doc.context, doc.message, payload, doc.address if ok else None,
                           doc.signature)
        if ok:
            require(counts == work(self.model.PK, doc.context, doc.message, doc.signature),
                    f"digest calls {counts} differ from an offline verification")
        return counts

    def path(self):
        return self.model.path()

    def stored(self):
        return len(self.model.PK) + sum(map(len, self.model.held))


def replays(lean, key, history, held=()):
    """One history from one state through Lean's `replay` and through the model's. The
    addresses, the rebuilt signatures and the final state must be the same. Returns them."""
    global replayed
    name = lean.fresh()
    if held:
        lean.load(name, key, list(held))
    else:
        lean.root(name, key)
    answers = lean.replay(name, history)
    expected, last = model.replay(key, history, held)
    require(answers == expected, "Lean and Python replays differ")
    require(lean.dump(name)[:2] == (key, last.held), "Lean and Python replays end in other states")
    replayed += len(history)
    return answers, last.held


# ------------------------------------------------------------------------ scenarios --
def sizes():
    """Compare unframed signature sizes for every profile."""
    z = compact.size(3, 0x22)
    require((z.sent(0), z.sent(1), z.sent(2)) == (28137, 18648, 9160), "payload sizes of 0x22")
    require((z.public_key, z.child_record, z.state_to_rebuild()) == (397, 9488, 19373),
            "state sizes of 0x22")
    for profile in range(256):
        z = compact.size(3, profile)
        lengths = [z.sent(k) for k in range(z.depth)]
        require(lengths == sorted(set(lengths), reverse=True), f"lengths of 0x{profile:02x}")
    passed("payload sizes of profile 0x22: 28,137, 18,648 and 9,160 bytes",
           "every profile has one length per number of certificates left out")


def two_levels(lean):
    """The model's own signer in little time: two levels of 512 and three slots."""
    docs = Docs(Signer(bytes(range(64)), 0x10))
    chain = Chain(lean, docs.signer.PK)
    chain.send(docs(0, 0), 1, ok=False)                # nothing is held yet
    chain.send(docs(0, 0), 0)
    for i in (1, 7, 3, 511):
        chain.send(docs(0, i), 1)
    chain.send(docs(1, 0), 1, ok=False)                # stale: the held certificate opens (0)
    chain.send(docs(1, 0), 0)
    chain.send(docs(1, 1), 1)
    chain.send(docs(0, 2), 1, ok=False)                # a late signature from the closed slot
    chain.send(docs(0, 2), 0)
    require(chain.path() == (1,), "the held path moved back")
    chain.send(docs(1, 2), 1)
    passed("the model's signer on profile 0x10: first use, steady state, rollover",
           "every accepted payload rebuilds the model's detached signature")


def story(lean, docs, label, vector=False):
    """One bottom slot of profile 0x22: first use, steady state, gaps, the block boundary."""
    s, first = docs.signer, docs(0, 0, 0)
    if vector:
        require(hashlib.sha512(first.signature).hexdigest() == PUBLISHED, "the §9 vector")
    chain = Chain(lean, s.PK)
    for k in (2, 1):
        chain.send(first, k, ok=False)                 # nothing is held yet
    require(chain.send(first, 0)[1] == 4, "SHA3-512 calls at (0,0,0)")
    require((chain.path(), chain.stored()) == ((0, 0), 19373), "state after first use")
    passed(f"first use, {label}", "the detached signature is needed: 28,137 bytes sent, "
           "then 19,373 bytes of state")

    for address in [(0, 0, 1), (0, 0, 8), (0, 0, 3), (0, 0, 1023), (0, 0, 1024)]:
        payload = model.cut(s.PK, docs(*address).signature, 2)
        require(len(payload) == 9160, "steady payload")
        chain.send(docs(*address), 2)
    passed(f"steady state, {label}", "9,160 bytes rebuild the signature, with a gap, out of "
           "order and across the block boundary 1023/1024")

    for k in (2, 1, 0, 2):
        chain.send(docs(0, 0, 9), k)
    require(chain.path() == (0, 0), "one slot")
    passed(f"one signature cut three ways gives the same bytes and state, {label}")

    doc = docs(0, 0, 10)
    record = model.cut(s.PK, doc.signature, 2)
    counts = [chain.step(c, m, record, None) for c, m in
              [(b"exampld", doc.message), (b"", doc.message), (CTX, b""), (CTX, doc.message + b"\0")]]
    # Both held certificates pass again. The message record fails XMSS before its chain.
    require(all(sha3 == 3 for _, sha3 in counts), f"wrong input: SHA3-512 calls {counts}")
    chain.send(doc, 2)
    passed(f"another context or message, {label}", "refused after both certificates "
           "passed, then the payload is accepted from the unchanged state")


def rollovers(lean, docs, label):
    """Both slot rollovers, late signatures from closed slots, the last position."""
    s = docs.signer
    chain = Chain(lean, s.PK)
    chain.send(docs(0, 0, 0), 0)
    chain.send(docs(0, 0, 2047), 2)

    chain.send(docs(0, 1, 0), 2, ok=False)             # stale: the held certificate opens (0,0)
    require(len(model.cut(s.PK, docs(0, 1, 0).signature, 1)) == 18648, "rollover payload")
    chain.send(docs(0, 1, 0), 1)
    require(chain.path() == (0, 1), "bottom rollover")
    chain.send(docs(0, 1, 3), 2)

    chain.send(docs(0, 0, 2), 2, ok=False)             # a late signature from the closed slot
    chain.send(docs(0, 0, 2), 1)                       # reuses the root certificate alone
    chain.send(docs(0, 0, 2), 0)
    require(chain.path() == (0, 1), "the held path moved back")
    chain.send(docs(0, 1, 4), 2)

    chain.send(docs(0, 2047, 2047), 2, ok=False)       # a gap of 2,045 bottom slots
    chain.send(docs(0, 2047, 2047), 1)
    require(chain.path() == (0, 2047), "gap")

    for k in (2, 1):
        chain.send(docs(1, 0, 0), k, ok=False)         # stale at the root level
    chain.send(docs(1, 0, 0), 0)
    require(chain.path() == (1, 0), "middle rollover")
    chain.send(docs(1, 0, 1), 2)

    chain.send(docs(0, 2047, 5), 1, ok=False)          # the held root certificate opens (1)
    chain.send(docs(0, 2047, 5), 0)
    require(chain.path() == (1, 0), "the held path moved back")
    chain.send(docs(2047, 2047, 2047), 0)
    require(chain.path() == (2047, 2047), "last slot")
    passed(f"both slot rollovers, {label}",
           "18,648 bytes at (0,1,0), 28,137 at (1,0,0), late signatures leave the held path")


def reorganisation(lean, docs, label):
    """A chain returns to an earlier state. Then a reader rebuilds every signature."""
    s = docs.signer
    chain = Chain(lean, s.PK)
    chain.send(docs(0, 0, 0), 0)
    chain.send(docs(0, 0, 1), 2)
    block = chain.fork()                               # the state of the fork block
    chain.send(docs(0, 1, 0), 1)
    chain.send(docs(0, 1, 3), 2)
    old = list(chain.model.held)

    chain = block.fork()                               # the other branch starts there
    chain.send(docs(0, 1, 3), 2, ok=False)             # its certificate left with the old branch
    chain.send(docs(0, 1, 3), 1)                       # the same signature, cut longer
    chain.send(docs(0, 1, 0), 2)
    chain.send(docs(0, 0, 2), 1)
    require(chain.model.held == old, "two branches with the same signatures hold other bytes")
    passed(f"restoring the state of an earlier block, {label}",
           "a payload that relied on the dropped branch is refused, then resent longer")

    # A reader with the pinned key and the root's transactions, the refused one included.
    for start in (0, 2, len(chain.log) - 1):
        held = chain.log[start - 1][4] if start else []
        reader = Chain(lean, s.PK, held)
        for context, message, payload, want, _ in chain.log[start:]:
            reader.step(context, message, payload, want)
        require(reader.model.held == chain.model.held, "a reader ended in another state")
        answers, last = replays(lean, s.PK, [t[:3] for t in chain.log[start:]], held)
        require([a and a[0] for a in answers] == [t[3] for t in chain.log[start:]]
                and last == chain.model.held, "replay")
    kept = [t for t in chain.log if t[3] is not None]
    answers, last = replays(lean, s.PK, [t[:3] for t in kept])
    require([a[1] for a in answers] == [docs(*t[3]).signature for t in kept]
            and last == chain.model.held, "replay without the refused transaction")
    passed(f"a reader replays the root's transactions, {label}",
           "from the pinned key and from two checkpoints: the same signatures and state")


def long_history(lean, docs):
    """A history too long for a replay that keeps one stack frame per transaction. Such a
    replay ran out of an 8 MiB stack between 100,000 and 200,000 transactions."""
    s = docs.signer
    first, second, third = docs(0, 0, 0), docs(0, 0, 1), docs(0, 1, 0)
    noise = [(CTX, U32(i), b"") for i in range(500_000)]        # refused before any digest
    history = ([(first.context, first.message, first.signature)] + noise
               + [(second.context, second.message, model.cut(s.PK, second.signature, 2))] + noise
               + [(third.context, third.message, model.cut(s.PK, third.signature, 1))])
    answers, held = replays(lean, s.PK, history)
    require([a for a in answers if a] == [(d.address, d.signature) for d in (first, second, third)]
            and held == compact.split(3, s.profile, third.signature)[0], "a long replay")
    passed(f"one replay of {len(history):,} transactions",
           "three accepted among 1,000,000 refused: the model's signatures and state")


def two_nodes(lean, docs, label):
    """Why the whole state is consensus state. A node that kept the certificates of a
    dropped branch answers the same payload differently from a node that restored its
    state. Two nodes that restore it agree, also when one is a new process that loaded
    the stored bytes."""
    s = docs.signer
    node = Chain(lean, s.PK)
    node.send(docs(0, 0, 0), 0)
    block = node.fork()                                # the state of the fork block
    node.send(docs(0, 1, 0), 1)                        # a branch the chain drops later
    kept, restored = node.fork(), block.fork()
    kept.send(docs(0, 1, 3), 2)                        # accepted from the dropped branch
    restored.send(docs(0, 1, 3), 2, ok=False)          # refused: the two nodes disagree
    passed(f"a node that kept the certificates of a dropped branch, {label}",
           "accepts a payload that a node with the restored state refuses")

    key, held, _ = lean.dump(block.name)               # what a node stores for the fork block
    other = Lean()                                     # a node that starts again from it
    first, second = block.fork(), Chain(other, key, held)
    for doc, k, ok in [(docs(0, 1, 3), 2, False), (docs(0, 1, 3), 1, True),
                       (docs(0, 1, 4), 2, True), (docs(1, 0, 0), 2, False),
                       (docs(1, 0, 0), 0, True), (docs(1, 0, 1), 2, True),
                       (docs(0, 0, 2), 0, True)]:
        first.send(doc, k, ok)
        second.send(doc, k, ok)
        require(second.model.held == first.model.held, "two nodes with one state differ")
    other.close()
    answers, last = replays(lean, s.PK, [t[:3] for t in first.log])
    require(last == first.model.held and [a and a[0] for a in answers] == [t[3] for t in first.log],
            "the restored nodes differ from a replay from the key")
    passed(f"two nodes that restore the state of the fork block, {label}",
           "one in a new process: the verdicts and stored bytes of a replay from the key")


def stuck(lean, docs, label):
    """A held certificate whose first four bytes were altered. Whole signatures still
    verify, and no false acceptance follows. But the store is replaced only by a later
    slot, and for a first digit of b or more there is none. A node gets its state back
    by replaying the chain's history from the key."""
    s = docs.signer
    good = Chain(lean, s.PK)
    good.send(docs(0, 0, 0), 0)
    held = list(good.model.held)
    later = [docs(0, 0, 1), docs(0, 1, 0), docs(1, 0, 0), docs(2047, 2047, 2047)]
    for digit in (2048, 2**32 - 1):                    # no position of this profile
        bad = Chain(lean, s.PK, [U32(digit) + held[0][4:], held[1]])
        for doc in later:
            bad.send(doc, 2, ok=False)
            bad.send(doc, 0)
            require(bad.path() == (digit, 0), "an altered digit was replaced")
    ahead = Chain(lean, s.PK, [U32(5) + held[0][4:], held[1]])     # a slot not reached yet
    for doc in later[:3]:
        ahead.send(doc, 2, ok=False)
        ahead.send(doc, 0)
        require(ahead.path() == (5, 0), "an earlier slot replaced a later path")
    ahead.send(later[3], 0)                            # the first slot after it
    ahead.send(later[3], 2)
    require(ahead.path() == (2047, 2047), "a later slot did not replace the altered store")
    low = Chain(lean, s.PK, [held[0], U32(2048) + held[1][4:]])   # the second digit
    low.send(later[0], 2, ok=False)
    low.send(later[0], 1)                              # the root certificate is intact
    low.send(later[1], 1)
    require(low.path() == (0, 2048), "an altered second digit was replaced under its parent")
    low.send(later[2], 0)                              # the next root position is later
    low.send(docs(1, 0, 1), 2)
    require(low.path() == (1, 0), "the next root position did not replace the store")
    passed(f"an altered digit in a held certificate, {label}",
           "whole signatures verify; a first digit of b or more is never replaced")

    node = Chain(lean, s.PK)                           # the chain's own history and state
    for doc, k in [(docs(0, 0, 0), 0), (later[0], 2), (later[1], 1), (later[2], 0)]:
        node.send(doc, k)
    answers, state = replays(lean, s.PK, [t[:3] for t in node.log])
    require(state == node.model.held, "a replay from the key gave another state")
    mended = Chain(lean, s.PK, state)                  # the damaged node, with that state
    for doc, k, ok in [(docs(1, 0, 1), 2, True), (docs(0, 0, 2), 2, False),
                       (docs(0, 0, 2), 0, True)]:
        node.send(doc, k, ok)
        mended.send(doc, k, ok)
        require(mended.model.held == node.model.held, "the mended node left the chain's state")
    passed(f"a node with a damaged copy replays the chain's history, {label}",
           "from the key: it holds the chain's state again and answers as the chain does")


def failures(lean, docs, label):
    """One digest call fails. Lean proves what must follow (`step_failAt`): a step that
    reaches the call returns nothing, and a step that does not reach it is unchanged.
    Here the native step is an error for every failing call tried, the first and the
    last included, also where the verdict would have been a refusal. The stored state is
    the one before, also where the step without the failure replaces a certificate. With
    the failing call one past the last, the answer, the rebuilt bytes and the next state
    are those of the step without it. The call fails once: a step that asked again
    would get its digest and return a verdict."""
    s = docs.signer
    chain = Chain(lean, s.PK)
    chain.send(docs(0, 0, 0), 0)
    same, next_slot = docs(0, 0, 1), docs(0, 1, 0)
    short = model.cut(s.PK, same.signature, 2)
    cases = [("accepted, the state stays", same, same.message, short, True, False),
             ("accepted, a certificate is replaced", next_slot, next_slot.message,
              model.cut(s.PK, next_slot.signature, 1), True, True),
             ("another message", same, same.message + b"!", short, False, False),
             ("a flipped last byte", same, same.message, flip(short, len(short) - 1), False,
              False)]
    tried = 0
    for title, doc, message, payload, ok, moves in cases:
        want = doc.address if ok else None
        before = lean.dump(chain.name)
        twin = chain.fork()
        sha512_calls, sha3_calls = twin.step(doc.context, message, payload, want, doc.signature)
        total = sha512_calls + sha3_calls
        require(total > 1000, f"{title}: the step made only {total} digest calls")
        require((lean.dump(twin.name) != before) == moves,
                f"{title}: the step without a failure was expected to "
                f"{'change' if moves else 'keep'} the state")
        for n in sorted({0, 1, sha3_calls, total // 2, total - 2, total - 1}):
            answer = lean.step(chain.name, doc.context, message, payload, fail=n)
            require(answer[0] == "error" and answer[1] + answer[2] == n,
                    f"{title}: failing call {n} of {total} gave {answer[:3]}")
            require(lean.dump(chain.name) == before, f"{title}: a failed step changed the state")
            tried += 1
        late = chain.fork()
        answer = lean.step(late.name, doc.context, message, payload, fail=total)
        require(answer == (want, sha512_calls, sha3_calls, doc.signature if want else None),
                f"{title}: a failing call that is never made changed the step")
        require(lean.dump(late.name) == lean.dump(twin.name),
                f"{title}: a failing call that is never made changed the next state")
    unknown = short[:-1]                               # no digest is asked for
    require(lean.step(chain.name, doc.context, doc.message, unknown, fail=0)[:3] == (None, 0, 0),
            "a payload of no known length reached a failing digest call")
    passed(f"one failing digest call in a step, {label}",
           f"{tried} calls tried: an error, never a verdict, and the state before")

    history = [(d.context, d.message, model.cut(s.PK, d.signature, k))
               for d, k in [(docs(0, 0, 0), 0), (docs(0, 0, 1), 2), (docs(0, 0, 2), 2),
                            (docs(0, 0, 1), 1)]]
    answers, last = replays(lean, s.PK, history)
    calls = [sum(work(s.PK, d.context, d.message, d.signature))
             for d in (docs(0, 0, 0), docs(0, 0, 1), docs(0, 0, 2), docs(0, 0, 1))]
    name = lean.fresh()
    lean.root(name, s.PK)
    for n in (0, calls[0] - 1, calls[0], calls[0] + calls[1] + 7, sum(calls) - 1):
        require(lean.replay(name, history, fail=n) == "error",
                f"a replay with failing call {n} of {sum(calls)} returned verdicts")
        require(lean.dump(name)[:2] == (s.PK, []), "a failed replay stored a state")
    require(lean.replay(name, history, fail=sum(calls)) == answers
            and lean.dump(name)[:2] == (s.PK, last),
            "a failing call that is never made changed the replay")
    passed(f"one failing digest call in a replay, {label}",
           "no verdict for any transaction, and nothing stored")


def damaged(lean, docs, full):
    """Certificates that are missing, altered or cut at the wrong place."""
    s = docs.signer
    good = Chain(lean, s.PK)
    good.send(docs(0, 0, 0), 0)
    key, held, doc = s.PK, list(good.model.held), docs(0, 0, 1)
    size = len(held[0])
    # The digit, the disclosure, the child's endpoint and XMSS identifier, then the leaf
    # number, the randomizer, one WOTS+ value and the last authentication node.
    spots = [0, 3, 4, 67, 68, 135, 395, 399, 400, 463, 464 + 64 * 77, size - 1]
    if full:
        spots = sorted(set(spots) | set(range(0, size, 97)))
    for which in (0, 1):
        for spot in spots:
            store = list(held)
            store[which] = flip(store[which], spot, spot % 8)
            bad = Chain(lean, key, store)
            bad.send(doc, 2, ok=False)
            bad.send(doc, 1, ok=which == 1)            # the payload carries its own certificate
            bad.send(doc, 0)                           # the detached signature needs no state
    passed("one flipped bit in a held certificate",
           f"{2 * len(spots)} stores: refused whenever the payload relies on that certificate")

    moved = Chain(lean, key, [held[0][:-1], held[0][-1:] + held[1]])
    for k in (2, 1):
        moved.send(doc, k, ok=False)                   # the same bytes, cut one byte early
    moved.send(doc, 0)
    short = Chain(lean, key, held[:1])
    short.send(doc, 2, ok=False)                       # the second certificate is missing
    short.send(doc, 1)
    short.send(docs(0, 0, 2), 2)
    passed("held certificates cut at the wrong byte, and one certificate missing")

    for k in (1, 2, 0):
        payload = model.cut(key, doc.signature, k)
        edges = [0, 3, 4, 67, len(payload) - 9160, len(payload) - 9160 + 67, len(payload) - 1]
        for spot in sorted(set(edges) | set(range(0, len(payload), 1009 if full else 4099))):
            good.step(doc.context, doc.message, flip(payload, spot, spot % 8), None)
        good.send(doc, k)
    passed("one flipped bit in the payload", "every cut is refused, then accepted unaltered")


def cross_root(lean, docs_a, docs_b, label):
    """Valid certificates and payloads of another root."""
    a, b = docs_a.signer, docs_b.signer
    one, two = Chain(lean, a.PK), Chain(lean, b.PK)
    one.send(docs_a(0, 0, 0), 0)
    two.send(docs_b(0, 0, 0), 0)
    theirs = docs_b(0, 0, 1)
    for k in (0, 1, 2):
        one.step(theirs.context, theirs.message, model.cut(b.PK, theirs.signature, k), None)
    ours = docs_a(0, 0, 1)
    for held in ([two.model.held[0], two.model.held[1]], [one.model.held[0], two.model.held[1]],
                 [two.model.held[0], one.model.held[1]]):
        mixed = Chain(lean, a.PK, held)
        mixed.send(ours, 2, ok=False)
        mixed.send(ours, 1, ok=held[0] == one.model.held[0])
        mixed.send(ours, 0)
    one.send(ours, 2)
    passed(f"certificates and payloads of another root, {label}",
           "refused under this root's key, wherever the other root's bytes stand")


def shapes(lean):
    """Every cut of one and of sixteen levels, the lengths next to each, other keys."""
    for profile, address in [(0x00, (5,)), (0x10, (3, 511)),
                             (0xF0, (3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3))]:
        s = Sparse(profile, [address])
        doc, chain, d = Docs(s)(*address), Chain(lean, s.PK), len(address)
        for k in range(1, d):
            chain.send(doc, k, ok=False)
        chain.send(doc, 0)
        require(len(chain.model.held) == d - 1 and chain.path() == address[:-1], "held path")
        for k in range(d):
            chain.send(doc, k)
            payload = model.cut(s.PK, doc.signature, k)
            for other in (payload[:-1], payload + b"\0"):
                require(chain.step(doc.context, doc.message, other, None) == (0, 0),
                        "a payload of no known length reached a digest")
        require(chain.step(doc.context, doc.message, b"", None) == (0, 0), "empty payload")
        chain.step(doc.context, doc.message, flip(doc.signature, 0), None)
        passed(f"every cut of profile 0x{profile:02x}",
               f"{d} level(s), {d} payload lengths, the lengths beside them refused")

    s = Sparse(0x22, [(0, 0, 0)])
    doc = Docs(s)(0, 0, 0)
    keys = [s.PK[:-1], s.PK + b"\0", b"", U32(4) + s.PK[4:], flip(s.PK, 4)]
    for key in keys:
        require(Chain(lean, key).step(doc.context, doc.message, doc.signature, None) == (0, 0),
                "a malformed key reached a digest")
    spoof = Chain(lean, s.PK[:5] + bytes(64) + s.PK[69:])
    spoof.send(doc, 0, ok=False)
    passed("keys of another length, version, profile or instance value accept nothing")

    # Not a relabelled key: the 256-bit candidate's own key and a signature it verifies.
    candidate = cylor256.Signer(bytes(range(64)), 0x10)
    made = candidate.sign(CTX, b"m")
    require(cylor256.verify(candidate.PK, CTX, b"m", made) == (0, 0), "the candidate's signature")
    chain = Chain(lean, candidate.PK)
    for payload in (made, compact.sent(4, 0x10, made, 1)):
        require(chain.step(CTX, b"m", payload, None) == (0, 0), "a version 4 key reached a digest")
    passed("a valid key and signature of the 256-bit candidate", "refused: the transport is version 3")


def provider(s, doc):
    """Without a digest provider a well-formed step is an error and never a verdict."""
    def run(payload):
        data = b"".join(command.encode() + b"\n" + b"".join(f"{len(x)}\n".encode() + x for x in f)
                        for command, f in [("root a", [s.PK]),
                                           ("step a", [doc.context, doc.message, payload])])
        return subprocess.run([EXE], input=data, capture_output=True, env=env)

    with TemporaryDirectory() as tmp:
        config = Path(tmp) / "null.cnf"
        config.write_text("openssl_conf = init\n[init]\nproviders = providers\n"
                          "[providers]\nnull = no_digests\n[no_digests]\nactivate = 1\n")
        env = dict(os.environ, OPENSSL_CONF=str(config))
        failed = run(doc.signature)
        require(failed.returncode != 0 and failed.stdout == b"ok\n"
                and b"OpenSSL digest failed" in failed.stderr, f"provider failure: {failed}")
        short = run(doc.signature[:-1])
        require(short.returncode == 0 and short.stdout == b"ok\ninvalid;0;0\n",
                f"a payload of no known length: {short}")
    passed("a failing digest provider is an error; a payload of no known length is still refused")


def cost(lean, docs):
    """Seconds per check in one native process: rebuilding, verifying and the next state.
    Only the first row of each address replaces certificates: there nothing is held yet.
    In the other rows the chain already holds the certificates of the signature."""
    s = docs.signer
    print("\nObserved cost of one check, profile 0x22, 200 checks in one process")
    print(f"  {'payload':54} {'bytes':>7} {'SHA-512':>8} {'SHA3-512':>9} {'ms':>6}")
    for address in [(0, 0, 0), (2047, 2047, 2047)]:
        doc, empty, chain = docs(*address), Chain(lean, s.PK), Chain(lean, s.PK)
        chain.send(doc, 0)
        for state, k, name in [(empty, 0, "detached signature, nothing held"),
                               (chain, 0, "detached signature"),
                               (chain, 1, "one certificate reused"),
                               (chain, 2, "both certificates reused")]:
            payload = model.cut(s.PK, doc.signature, k)
            calls = work(s.PK, doc.context, doc.message, doc.signature)
            seconds = lean.time(state.name, 200, doc.context, doc.message, payload)
            print(f"  {name + ' at ' + str(address):54} {len(payload):>7,} {calls[0]:>8,} "
                  f"{calls[1]:>9,} {1000 * seconds:>6.1f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--full", action="store_true",
                        help="repeat the rollovers and the second root with the model's signer")
    full = parser.parse_args().full
    started = time.time()
    sizes()
    lean = Lean()
    two_levels(lean)
    sparse, other = Docs(Sparse(0x22, STORY)), Docs(Sparse(0x22, STORY, tag=b"b"))
    story(lean, sparse, "keys without trees")
    rollovers(lean, sparse, "keys without trees")
    reorganisation(lean, sparse, "keys without trees")
    two_nodes(lean, sparse, "keys without trees")
    stuck(lean, sparse, "keys without trees")
    failures(lean, sparse, "keys without trees")
    damaged(lean, sparse, full)
    cross_root(lean, sparse, other, "keys without trees")
    shapes(lean)
    provider(sparse.signer, sparse(0, 0, 0))
    if full:
        real = Docs(Signer(bytes(range(64)), 0x22))
        story(lean, real, "the model's signer on the §9 root", vector=True)
        rollovers(lean, real, "the model's signer")
        reorganisation(lean, real, "the model's signer")
        two_nodes(lean, real, "the model's signer")
        stuck(lean, real, "the model's signer")
        failures(lean, real, "the model's signer")
        cross_root(lean, real, Docs(Signer(bytes(range(1, 65)), 0x22)), "the model's signer")
        long_history(lean, sparse)
        cost(lean, real)
    lean.close()
    print(f"\nLean and Python agreed on {steps} steps and {replayed:,} replayed transactions "
          f"in {time.time() - started:.0f} seconds")


if __name__ == "__main__":
    sys.exit(main())
