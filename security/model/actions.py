"""An immutable application snapshot over the Python compact transport."""
from dataclasses import dataclass, replace

import chain
from cylor import F


def context(chain_id, application):
    return F(b"chain-application", chain_id, application)


def message(identifier, body):
    return F(b"action", identifier, body)


@dataclass(frozen=True)
class Snapshot:
    chain_id: bytes
    application: bytes
    key: bytes
    held: tuple = ()
    bindings: tuple = ()   # (identifier, first body) in order of acceptance
    receipts: tuple = ()

    def step(self, identifier, body, payload):
        """Return a complete replacement, or None on refusal. Digest errors propagate."""
        root = chain.Root(self.key, self.held)
        verdict = root.step(context(self.chain_id, self.application),
                            message(identifier, body), payload)
        if verdict is None:
            return None
        bindings = dict(self.bindings)
        if identifier in bindings:
            kind = "retry" if bindings[identifier] == body else "conflict"
            effect = None
        else:
            kind = "first"
            bindings[identifier] = body
            effect = (identifier, body)
        return replace(self, held=tuple(root.held), bindings=tuple(bindings.items()),
                       receipts=self.receipts + ((verdict, kind, effect),))
