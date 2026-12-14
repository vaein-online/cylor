"""Drive the Lean signer through restarts and storage faults. Compare every byte with the model.
Add --full for the published vector and the three-level scenarios.

    bench = Bench(case, 0x22)
    bench.open()
    bench.signature((0, 0, 0), calls=3)     # two certificates and the message
    bench.crash()
    bench.open(cold=True)
    bench.signature((0, 0, 1), calls=1)     # the stored certificates, one new XMSS call

`signature` checks the bytes against the Python signer at that address, verifies
them and counts the XMSS calls. Storage lives in the bench process and survives
each session. Nothing chooses an address. `skip` spends the next positions the
way an owner does that loses the answer to a reservation which landed.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import subprocess
import sys
import unittest

import cylor
from test_crypto import ROOT_ID, SECURITY


EXE = SECURITY / "lean/crypto/.lake/build/bin/checkSigning"
MASTER = bytes(range(64))
PUBLISHED = (
    "3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011a"
    "fd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999"
)


def single(case):
    """Every storage outcome on profile 0x00, one slot of 512 positions without children."""
    bench = Bench(case, 0x00)

    # Stop the cold build just after one stride. No partial cache is usable.
    bench.open()
    case.assertEqual(bench.ask("trip", "link", 33), ["armed"])
    case.assertEqual(bench.sign(), (0, "crashed provider failure link"))
    bench.links(33)
    case.assertEqual(bench.stored()[1:], ([0], []))
    case.assertEqual(bench.sign(), (0, "closed"))

    # The stored key carries another root descriptor. Opening cannot tell without
    # the trees. The slot refuses before it reserves anything.
    bench.tamper("key")
    bench.open()
    case.assertEqual(bench.sign(), (0, "failed stored descriptor"))
    case.assertEqual(bench.sign(), (0, "closed"))
    bench.tamper("key")
    case.assertEqual(bench.stored()[1:], ([0], []))
    case.assertEqual(bench.ask("open", "other")[0], "error")      # another seed

    bench.open()
    first = bench.signature((0,), calls=1)
    case.assertEqual(first.certificates, [])
    bench.links(31)    # the descriptor check already built the slot

    # Stop the warm lookup on the last link before the reservation of (1).
    case.assertEqual(bench.ask("trip", "link", 30), ["armed"])
    case.assertEqual(bench.sign(), (0, "crashed provider failure link"))
    bench.links(30)
    case.assertEqual(bench.stored()[1:], ([1], []))
    case.assertEqual(bench.sign(), (0, "closed"))
    bench.crash()
    bench.open()
    # Link 31 does not occur. Opening hashes the root identifier, and the
    # next cold build walks more than 31 links. Neither may trip this fault.
    case.assertEqual(bench.ask("trip", "link", 31), ["armed"])
    bench.signature((1,), calls=1)
    bench.links(30)
    bench.crash()
    bench.open(cold=True)
    bench.links(30)

    # The reservation of (2) lands and its answer is lost. The position is spent.
    bench.lose("new", write=1)
    case.assertEqual(bench.sign(), (0, "storage-error"))
    case.assertEqual(bench.sign(), (0, "closed"))
    case.assertEqual(bench.stored()[1], [3])
    bench.open()

    # Neither the reservation nor its answer arrives. The position stays free.
    bench.lose("old", write=1)
    case.assertEqual(bench.sign(), (0, "storage-error"))
    case.assertEqual(bench.stored()[1], [3])
    bench.open()

    # The reservation of (3) is acknowledged. Another owner acquires the root
    # before XMSS starts. The first owner must not sign.
    bench.lose("owner", write=1)
    case.assertEqual(bench.sign(), (0, "lost-ownership"))
    case.assertEqual(bench.sign(), (0, "closed"))

    # A second owner opens. The first one is refused at its next write.
    generation = bench.open()
    stale = bench.session
    case.assertEqual(bench.open(), generation + 1)
    owner = bench.session
    bench.use(stale)
    case.assertEqual(bench.sign(), (0, "lost-ownership"))
    case.assertEqual(bench.sign(), (0, "closed"))
    bench.use(owner)

    # A second thread tries to sign after the reservation. It gets closed.
    # The provider dies inside XMSS. That leaf is spent and nothing is released.
    case.assertEqual(bench.ask("overlap"), ["armed"])
    bench.trip()
    case.assertEqual(bench.sign(address=(4,)), (1, "crashed provider failure"))
    case.assertEqual(bench.sign(), (0, "closed"))
    case.assertEqual(bench.stored(), (generation + 1, [5], []))
    bench.open()

    # With a healthy provider the same overlap leaves the session usable.
    case.assertEqual(bench.ask("overlap"), ["armed"])
    bench.signature((5,), calls=1, message=bytes(range(256)) * 800)     # 200 KiB
    bench.signature((6,), calls=1)

    # Fail the first PRF after XMSS entry and F inside a WOTS+ chain.
    # Neither attempt returns a signature. Each restart skips the spent leaf.
    for i, target in ((7, "randomizer"), (8, "chain")):
        case.assertEqual(bench.ask("trip", target), ["armed"])
        case.assertEqual(bench.sign(address=(i,)), (1, f"crashed provider failure {target}"))
        case.assertEqual(bench.sign(), (0, "closed"))
        case.assertEqual(bench.stored()[1:], ([i + 1], []))
        bench.open()
    bench.signature((9,), calls=1)

    bench.skip(501)                                    # (10) to (510)
    bench.signature((511,), calls=1)
    bench.links(0)
    case.assertEqual(bench.sign(), (0, "exhausted"))
    bench.crash()
    bench.open()
    case.assertEqual(bench.sign(), (0, "exhausted"))
    # Race the return of the machine without spending any more positions.
    # The number of busy replies depends on scheduling. The final reply does not.
    after = bench.ask("race", 100000)[-1]
    case.assertEqual(bench.stored()[1:], ([512], []))
    case.assertEqual(bench.audit(randomizers={(7,)}),
                     [(0,), (1,), (4,), (5,), (6,), (7,), (8,), (9,), (511,)])
    case.assertEqual(after, "exhausted")


def published(case):
    """§9, a restart and both sides of a block boundary on profile 0x22."""
    bench = Bench(case, 0x22)
    case.assertEqual(bench.model.R, ROOT_ID)
    case.assertEqual(bench.open(), 1)
    first = bench.signature((0, 0, 0), calls=3, message=cylor.U32(0))
    bench.links(3 * (2048 + 31))    # one endpoint walk and one lookup per level
    case.assertEqual(len(first.raw), 28137)
    case.assertEqual(hashlib.sha512(first.raw).hexdigest(), PUBLISHED)
    case.assertEqual(bench.stored(), (1, [0, 0, 1], first.certificates))

    bench.crash()
    case.assertEqual(bench.open(cold=True), 2)         # rebuild the trees from the seed
    second = bench.signature((0, 0, 1), calls=1)
    bench.links(2048 + 30)          # only the bottom slot is rebuilt
    case.assertEqual(second.certificates, first.certificates)

    # The reservation of (0, 0, 2) lands and its answer is lost. The position is spent.
    bench.lose("new", write=1)
    case.assertEqual(bench.sign(), (0, "storage-error"))
    case.assertEqual(bench.sign(), (0, "closed"))
    case.assertEqual(bench.stored()[1], [0, 0, 3])
    bench.open()

    bench.skip(1020)                                   # (0, 0, 3) to (0, 0, 1022)
    last = bench.signature((0, 0, 1023), calls=1)      # last leaf of block 0
    bench.links(0)
    after = bench.signature((0, 0, 1024), calls=1)     # first leaf of block 1
    bench.links(31)
    case.assertEqual(last.certificates, first.certificates)
    case.assertEqual(after.certificates, first.certificates)
    case.assertEqual(bench.audit(), [
        (0,), (0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 1023), (0, 0, 1024)])


def activation(case):
    """Lost child activations and both rollovers on the three-level profile 0x20."""
    bench = Bench(case, 0x20)
    bench.open()

    # The certificate for child (0) is signed. Its installation never lands.
    bench.lose("old", write=2)
    case.assertEqual(bench.sign(), (1, "storage-error"))
    case.assertEqual(bench.sign(), (0, "closed"))
    case.assertEqual(bench.stored(), (1, [1], []))
    case.assertEqual(bench.open(), 2)
    first = bench.signature((1, 0, 0), calls=3)        # everything under (0) is spent

    # Lower rollover. The installation of child (1, 1) lands. Only its answer is lost.
    bench.skip(511)                                    # (1, 0, 1) to (1, 0, 511)
    bench.lose("new", write=2)
    case.assertEqual(bench.sign(), (1, "storage-error"))
    generation, counters, kept = bench.stored()
    case.assertEqual(counters, [1, 1, 0])
    case.assertEqual(kept, [first.certificates[0], bench.model.child_record((1,), 1)])
    bench.open()
    lower = bench.signature((1, 1, 0), calls=1)        # one call: no certificate is signed again
    case.assertEqual(lower.certificates, kept)

    # Upper rollover.
    bench.skip(511)                                    # (1, 1, 1) to (1, 1, 511)
    bench.skip(509)                                    # children (1, 2) to (1, 510)
    bench.signature((1, 511, 0), calls=2)
    bench.skip(510)
    final = bench.signature((1, 511, 511), calls=1)
    upper = bench.signature((2, 0, 0), calls=3)
    bench.links(2 * 512 + 29 + 31 + 31)    # two new slots, three lookups
    case.assertEqual(final.certificates[0], first.certificates[0])
    case.assertNotEqual(upper.certificates[0], first.certificates[0])
    case.assertEqual(bench.audit(), [
        (0,), (1,), (1, 0), (1, 0, 0), (1, 1), (1, 1, 0), (1, 511), (1, 511, 0),
        (1, 511, 511), (2,), (2, 0), (2, 0, 0)])


def exhaustion(case):
    """Altered certificates and the last position of the three-level profile 0x20."""
    bench = Bench(case, 0x20)
    bench.open()
    bench.skip(511)                                    # root children 0 to 510
    bench.signature((511, 0, 0), calls=3)

    # The deepest stored certificate names another descriptor. Its slot refuses
    # before it reserves anything.
    bench.tamper("certificate")
    bench.open()
    case.assertEqual(bench.sign(), (0, "failed stored descriptor"))
    bench.tamper("certificate")
    case.assertEqual(bench.stored()[1], [511, 0, 1])
    bench.open()

    # The owner is replaced after its reservation of (511, 0, 1) was acknowledged.
    bench.lose("owner", write=1)
    case.assertEqual(bench.sign(), (0, "lost-ownership"))
    bench.open()

    # The provider dies inside XMSS on (511, 0, 2).
    bench.trip()
    case.assertEqual(bench.sign(address=(511, 0, 2)), (1, "crashed provider failure"))
    bench.open()
    bench.signature((511, 0, 3), calls=1)

    bench.skip(508)                                    # (511, 0, 4) to (511, 0, 511)
    bench.skip(510)                                    # children (511, 1) to (511, 510)
    bench.signature((511, 511, 0), calls=2)
    bench.skip(510)
    last = bench.signature((511, 511, 511), calls=1)
    case.assertEqual(bench.sign(), (0, "exhausted"))
    bench.crash()
    bench.open()
    case.assertEqual(bench.sign(), (0, "exhausted"))
    case.assertEqual(bench.stored()[1:], ([511, 511, 512], last.certificates))
    case.assertEqual(bench.audit(), [
        (511,), (511, 0), (511, 0, 0), (511, 0, 2), (511, 0, 3), (511, 511),
        (511, 511, 0), (511, 511, 511)])


# `make crypto` runs the first scenario. `make signing` passes --full for all four.
FULL = "--full" in sys.argv
SCENARIOS = [single, published, activation, exhaustion] if FULL else [single]


# ---------------------------------------------------------------- plumbing --
class Signed:
    def __init__(self, profile, raw):
        _, _, descriptor, xmss = cylor.sizes(profile)
        size = 68 + descriptor + xmss
        levels = cylor.decode_profile(profile)[0]
        self.raw = raw
        self.certificates = [raw[1 + k * size:1 + (k + 1) * size] for k in range(levels - 1)]


class Bench:
    """One Lean bench process, next to an independent Python signer for the same seed."""

    def __init__(self, case, profile, exe=EXE):
        self.case, self.profile = case, profile
        self.model = cylor.Signer(MASTER, profile)
        self.documents = {}
        self.process = subprocess.Popen(
            [exe, str(profile), MASTER.hex()], text=True,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        case.addCleanup(self.close)
        case.assertEqual(self.ask("generate"), ["key", self.model.PK.hex(), self.model.R.hex()])

    def close(self):
        self.process.kill()
        self.process.communicate()

    def read(self):
        line = self.process.stdout.readline()
        if not line:
            raise AssertionError(self.process.stderr.read())
        return line.split()

    def ask(self, *words):
        self.process.stdin.write(" ".join(map(str, words)) + "\n")
        self.process.stdin.flush()
        return self.read()

    def open(self, cold=False):
        """Start a new owner. Returns its generation. The bench hands it the
        trees built so far, except on a cold start."""
        kind, generation, self.session = self.ask("open", *["cold"] * cold)
        self.case.assertEqual(kind, "opened")
        return int(generation)

    def use(self, session):
        """Send the next requests to this session. `self.session` names the last one opened."""
        self.ask("use", session)

    def crash(self):
        self.ask("crash")

    def lose(self, what, write):
        """Disturb an upcoming write. "old": the write and its answer are lost.
        "new": the write lands and its answer is lost. "owner": the write is
        acknowledged, then another owner acquires the root."""
        self.ask("lose", what, write)

    def tamper(self, what):
        """Alter the stored "key" or the deepest stored "certificate". Twice restores it."""
        self.ask("tamper", what)

    def links(self, count):
        self.case.assertEqual(self.ask("links"), [str(count)])

    def trip(self):
        """Fail the provider at the next XMSS message hash."""
        self.ask("trip", 1)

    def skip(self, count):
        """Spend the next positions as lost reservations and open a new owner."""
        self.case.assertEqual(self.ask("skip", count), ["skipped", str(count)])

    def sign(self, address=None, context=b"example", message=None):
        """Returns the XMSS call count and the reply. Name the address of a
        document that reaches XMSS, so that the audit can rebuild its input."""
        if message is None:
            message = cylor.U32(len(self.documents) + 1000)
        if address:
            self.documents[tuple(address)] = context, message
        calls, *reply = self.ask("sign", context.hex() or "-", message.hex() or "-")
        return (int(calls), " ".join(reply)) if reply[0] != "signature" else (int(calls), reply)

    def signature(self, address, calls, **document):
        count, (kind, raw) = self.sign(address, **document)
        raw = bytes.fromhex(raw)
        context, message = self.documents[address]
        self.case.assertEqual((count, kind), (calls, "signature"))
        self.case.assertEqual(raw, self.model.sign_at(address, context, message))
        self.case.assertEqual(cylor.verify(self.model.PK, context, message, raw), address)
        return Signed(self.profile, raw)

    def stored(self):
        """The durable record: the generation, the active child at each level
        followed by the next position of the deepest slot, and the certificates."""
        _, generation, frontier, *certificates = self.ask("stored")
        return (int(generation), [int(i) for i in frontier.split("/")],
                [bytes.fromhex(c) for c in certificates])

    def audit(self, randomizers=()):
        """Replay the owner's inputs on the pure machine. Each call that it
        requested must carry the document that was sent. Check the message
        hash input, or just the PRF index if that call failed first."""
        verdict, _, count = self.ask("audit")[1:]
        self.case.assertEqual(verdict, "ok")
        leaves = self.model.params[3]
        addresses = []
        for _ in range(int(count)):
            _, address, kind, context, message, leaf, root, data = self.read()
            *path, i = map(int, address.split("/"))
            if kind == "child":
                self.case.assertEqual((context, message), (".", "."))
                expected = self.model.child_input(path, i)
            else:
                document = bytes.fromhex(context[:-1]), bytes.fromhex(message[:-1])
                self.case.assertEqual(document, self.documents[(*path, i)])
                expected = self.model.message_input(path, i, *document)
            if (*path, i) in randomizers:
                self.case.assertEqual((root, data), ("randomizer", "."))
                self.case.assertEqual(bytes.fromhex(leaf), (i % leaves).to_bytes(32, "big"))
            else:
                self.case.assertEqual(bytes.fromhex(data), expected)
                self.case.assertEqual(bytes.fromhex(leaf), (i % leaves).to_bytes(64, "big"))
                self.case.assertEqual(bytes.fromhex(root), self.model.slot(path).keys[i // leaves].root)
            addresses.append((*path, i))
        self.case.assertEqual(self.read(), ["end"])
        return addresses


class SigningTest(unittest.TestCase):
    """Lean builds a slot in seconds, so the scenarios run side by side."""

    @classmethod
    def setUpClass(cls):
        # The model signers share one worker pool. Start it before any scenario
        # thread exists, so that no worker is forked from a threaded process.
        cylor.Signer(MASTER, 0x00)
        cls.cases = {f.__name__: unittest.TestCase() for f in SCENARIOS}
        pool = ThreadPoolExecutor(len(SCENARIOS))
        cls.runs = {f.__name__: pool.submit(f, cls.cases[f.__name__]) for f in SCENARIOS}
        pool.shutdown(wait=False)

    def finish(self, name):
        self.addCleanup(self.cases[name].doCleanups)
        self.runs[name].result()


for scenario in SCENARIOS:
    setattr(SigningTest, "test_" + scenario.__name__,
            lambda self, name=scenario.__name__: self.finish(name))


if __name__ == "__main__":
    unittest.main(argv=[word for word in sys.argv if word != "--full"])
