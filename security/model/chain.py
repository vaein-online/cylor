"""What a chain keeps for one root, and how it checks a signature sent without the
parent certificates it already holds.

    from chain import Root, cut

    root = Root(PK)                                # the pinned key, no certificate yet
    root.step(context, M1, sig1)                   # first use: the detached signature
    root.step(context, M2, cut(PK, sig2, 2))       # later: the message record alone

`step` returns `(address, detached signature)` or None. It rebuilds the detached
signature from the held certificates and the payload, then asks the offline verifier
of version 3. Nothing else decides. A refused payload changes nothing. A key of any
other version, the 256-bit candidate included, accepts nothing.

The rules, the same as security/lean/Cylor/Compact.lean:

- The payload length tells how many certificates were left out (`compact.rebuild`).
- The certificates of an accepted signature replace the held ones only when its slot
  comes later, in dictionary order of the digits. The held path never moves back.
- `Root` is a value. A chain that reorganises goes back to the value of the fork block.
"""
import compact
import cylor


def header(PK):
    """(3, profile) of a pinned version 3 key, or None for any other key."""
    return (3, PK[4]) if len(PK) >= 5 and PK[:4] == cylor.U32(3) else None


def cut(PK, signature, k):
    """What a sender transmits: the detached signature without its first k certificates."""
    return compact.sent(*header(PK), signature, k)


class Root:
    def __init__(self, PK, held=()):
        self.PK, self.held = PK, list(held)

    def path(self):
        """The slot the held certificates lead to: the first four bytes of each."""
        return tuple(int.from_bytes(c[:4], "big") for c in self.held)

    def step(self, context, M, payload):
        form = header(self.PK)
        signature = compact.rebuild(*form, self.held, payload) if form else None
        address = cylor.verify(self.PK, context, M, signature) if signature else None
        if address is None:
            return None
        if self.path() < address[:-1]:
            self.held = compact.split(*form, signature)[0]
        return address, signature


def replay(PK, transactions, held=()):
    """A reader without the chain's state: every transaction of the root in chain order,
    from the pinned key alone or from a checkpoint's certificates. Returns each detached
    signature with its address, None for a refused transaction, and the final state."""
    root = Root(PK, held)
    return [root.step(*t) for t in transactions], root
