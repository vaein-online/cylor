"""Compare every native Actions snapshot with the Python rule on real signatures."""
import subprocess
from pathlib import Path
from unittest.mock import patch

import actions
import chain
from test_compact import Sparse
from test_verify import flip, require

EXE = Path(__file__).resolve().parents[1] / "lean/crypto/.lake/build/bin/checkActions"
DOMAIN = b"chain", b"payments"
PAY = b"ab", b"c\x00"
OTHER = b"a", b"bc\x00"      # same concatenation, different boundaries


def fields(*items):
    return " ".join(x.hex() or "-" for x in items)


def snapshot(state, plain):
    """Compare bindings in identifier order and receipts newest first."""
    yield "domain " + fields(state.chain_id, state.application)
    yield "root " + fields(state.key, *state.held)
    effects = tuple(effect for _, _, effect in state.receipts if effect is not None)
    require(effects == state.bindings and len(dict(effects)) == len(effects), "Python effects")
    for identifier, body in sorted(state.bindings):
        yield "consumed " + fields(identifier) if plain else "binding " + fields(identifier, body)
    for (address, sig), kind, effect in reversed(state.receipts):
        suffix = "" if effect is None else " " + fields(*effect)
        yield ("valid" if plain else kind) + " " + "/".join(map(str, address)) + " " + fields(sig) + suffix
    yield "end"


class Bench:
    def __init__(self, key, domain=DOMAIN):
        self.current = actions.Snapshot(*domain, key)
        self.commands = [fields(*domain, key)]
        self.expected = []

    def check(self, status):
        self.expected.append((status, self.current))

    def save(self):
        self.commands.append("save")
        self.saved = self.current
        self.check("saved")

    def restore(self):
        self.commands.append("restore")
        self.current = self.saved
        self.check("restored")

    def send(self, tx, want, kind=None):
        self.commands.extend(["step", fields(*tx)])
        result = self.current.step(*tx)
        if want is None:
            require(result is None, "Python accepted an invalid transaction")
            self.check("refused")
        else:
            effect = tx[:2] if kind == "first" else None
            require(result and result.receipts[-1] == (want, kind, effect),
                    f"wrong verdict, classification or effect at {want[0]}")
            self.current = result
            self.check("accepted")

    def fail(self, tx):
        self.commands.extend(["fail", fields(*tx)])
        with patch("cylor.sha512", side_effect=OSError("injected SHA-512 failure")):
            try:
                self.current.step(*tx)
            except OSError:
                self.check("failed")
                return
            raise AssertionError("provider failure returned a verdict")

    def fail_replay(self, first, second):
        self.commands.extend(["fail-replay", fields(*first), fields(*second)])
        updated = self.current.step(*first)
        require(updated and updated.bindings != self.current.bindings, "expected a first use")
        with patch("cylor.sha3_512", side_effect=OSError("injected root failure")):
            try:
                updated.step(*second)
            except OSError:
                self.check("failed")
                return
            raise AssertionError("replay skipped the failure")

    def replay(self, txs):
        self.commands.append(f"replay {len(txs)}")
        for tx in txs:
            self.commands.append(fields(*tx))
            self.current = self.current.step(*tx) or self.current
        self.check("replayed")

    def expected_lines(self, plain):
        for status, state in self.expected:
            yield status
            yield from snapshot(state, plain)

    def compare(self):
        commands = "\n".join(self.commands) + "\n"
        for flags in ([], ["--set"], ["--ordered"], ["--ordered", "--set"]):
            result = subprocess.run([EXE, *flags], input=commands, text=True,
                                    stdout=subprocess.PIPE, check=True)
            lines = zip(result.stdout.splitlines(), self.expected_lines("--set" in flags), strict=True)
            for n, (line, want) in enumerate(lines):
                require(line == want, f"{flags} line {n}: Lean {line[:72]!r}, Python {want[:72]!r}")
        return len(self.expected)


def check_depth(profile, depth):
    """Two distinct identifiers can authorize identical bytes. Repeat the first
    under another position and change just the final byte, each at every cut."""
    addresses = [(0,) * (depth - 1) + (i,) for i in range(4)]
    signer = Sparse(profile, addresses, tag=b"actions-" + bytes([profile]))
    body = bytes(range(256))
    plan = [(b"one", body), (b"two", body), (b"one", body), (b"one", body[:-1] + b"\x00")]
    sigs = [signer.sign_at(addr, actions.context(*DOMAIN), actions.message(*action))
            for addr, action in zip(addresses, plan, strict=True)]

    def tx(i, k):
        return (*plan[i], chain.cut(signer.PK, sigs[i], k))

    b = Bench(signer.PK)
    b.send(tx(0, 0), (addresses[0], sigs[0]), "first")
    b.send(tx(1, depth - 1), (addresses[1], sigs[1]), "first")
    repeats = [tx(i, k) for k in range(depth) for i in (3, 2)]
    b.replay(repeats)
    pair = (((addresses[3], sigs[3]), "conflict", None), ((addresses[2], sigs[2]), "retry", None))
    require(b.current.receipts[2:] == pair * depth, f"expected {depth} conflicts and retries")
    count = b.compare()
    full = Bench(signer.PK)
    full.replay([tx(0, 0), tx(1, depth - 1)] + repeats)
    require(b.current == full.current, "full replay differs from checkpoint replay")
    return count + full.compare()


def check_growth():
    """Cross two table resizes with keys differing in length or only at the end."""
    identifiers = [b"\xff", b"\xff\x00"] + [b"\xff" * 255 + bytes([i]) for i in range(30)]
    signer = Sparse(0x00, [(i,) for i in range(len(identifiers))], tag=b"growth")
    body = b"same body"
    txs = [(key, body, signer.sign_at((i,), actions.context(*DOMAIN), actions.message(key, body)))
           for i, key in enumerate(identifiers)]

    def send(i, fresh):
        b.send(txs[i], ((i,), txs[i][2]), "first" if fresh else "retry")

    b = Bench(signer.PK)
    b.replay(txs[:8])
    b.save()
    b.fail_replay(txs[8], txs[9])
    b.replay(txs[8:])
    require(set(dict(b.current.bindings)) == set(identifiers), "lost a fresh identifier")
    send(31, False)
    send(0, False)
    send(2, False)
    b.restore()
    send(0, False)
    send(31, True)
    send(31, False)
    # The same saved root supports ascending, descending and interleaved
    # suffixes. No first use from one sibling may leak into the next.
    b.restore()
    b.replay(txs[8:][::-1])
    send(8, False)
    send(31, False)
    b.restore()
    b.replay(txs[8::2] + txs[9::2])
    send(15, False)
    b.restore()
    send(15, True)
    send(7, False)
    return b.compare()


def main():
    # Sign before running either branch. Snapshots never include the signer.
    plan = {(0, 0, 0): (b"", b""), (0, 0, 1): PAY, (0, 1, 0): PAY,
            (0, 1, 1): OTHER, (1, 0, 0): (PAY[0], b"another payment"), (1, 0, 1): PAY}
    signer = Sparse(0x22, plan, tag=b"actions")
    first, pay, again, other, reused, follow = plan
    signed = {addr: (addr, signer.sign_at(addr, actions.context(*DOMAIN), actions.message(*action)))
              for addr, action in plan.items()}

    def tx(addr, k):
        return (*plan[addr], chain.cut(signer.PK, signed[addr][1], k))

    b = Bench(signer.PK)
    b.send(tx(first, 2), None)
    b.send(tx(first, 1), None)
    b.send(tx(first, 0), signed[first], "first")
    b.send(tx(first, 2), signed[first], "retry")
    b.save()
    # The same two instructions can arrive in either order on sibling branches.
    b.send(tx(reused, 0), signed[reused], "first")
    b.send(tx(pay, 0), signed[pay], "conflict")
    b.send(tx(reused, 2), signed[reused], "retry")
    # Every cut can be the first use. All cuts then verify without another effect.
    for k in range(3):
        b.restore()
        b.send(tx(pay, k), signed[pay], "first")
        for j in range(3):
            b.send(tx(pay, j), signed[pay], "retry")

    b.send((*OTHER, tx(pay, 2)[2]), None)
    b.send((PAY[0], b"changed", tx(pay, 2)[2]), None)
    b.send((b"changed", PAY[1], tx(pay, 2)[2]), None)
    b.send((*PAY, flip(tx(pay, 2)[2], 80)), None)
    b.save()
    # A second signature of PAY moves the held slot. OTHER needs that update.
    b.send(tx(again, 2), None)
    b.fail(tx(again, 1))
    b.send(tx(again, 1), signed[again], "retry")
    b.send(tx(again, 2), signed[again], "retry")
    b.fail(tx(other, 2))
    b.send(tx(other, 2), signed[other], "first")
    # Only the valid conflict can supply the certificates for this short retry.
    b.send((*plan[reused], flip(tx(reused, 0)[2], 80)), None)
    b.fail(tx(reused, 0))
    b.send(tx(follow, 2), None)
    b.send(tx(reused, 0), signed[reused], "conflict")
    b.send(tx(follow, 2), signed[follow], "retry")
    b.send(tx(reused, 1), signed[reused], "conflict")
    b.send(tx(reused, 2), signed[reused], "conflict")
    b.send(tx(pay, 0), signed[pay], "retry")

    # Dropping this branch removes OTHER and both certificate updates, but PAY
    # stays spent. The same OTHER signature now needs a longer cut.
    b.restore()
    b.send(tx(follow, 2), None)
    b.send(tx(other, 2), None)
    b.send(tx(pay, 2), signed[pay], "retry")
    b.send(tx(other, 1), signed[other], "first")
    b.send(tx(again, 2), signed[again], "retry")
    b.send(tx(pay, 0), signed[pay], "retry")
    replacement = b.current
    b.restore()
    b.replay([tx(follow, 2), tx(other, 2), tx(pay, 2), tx(other, 1), tx(again, 2), tx(pay, 0)])
    require(b.current == replacement, "replacement branch replay")
    count = b.compare()

    for domain in [(b"other", DOMAIN[1]), (DOMAIN[0], b"other"), (b"chainp", b"ayments")]:
        b = Bench(signer.PK, domain)
        b.send(tx(pay, 0), None)
        count += b.compare()
    for profile, depth in [(0x00, 1), (0x10, 2), (0xf0, 16)]:
        count += check_depth(profile, depth)
    count += check_growth()
    print(f"PASS  signed actions: {count} snapshots each for hash and ordered sets and maps, "
          "every cut, conflicts, recent and old retries, growth, wrong domains, failures, sibling branches")


if __name__ == "__main__":
    main()
