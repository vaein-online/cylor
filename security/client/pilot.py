"""One synthetic publisher and two readers. Only the application v1 interface.

The caller supplies the current service, reader credentials and an offline
store per full pin. The caller alone decides when to permit each operation.
"""
from dataclasses import asdict

from cylor_v1 import Error, Record


def require(ok):
    if not ok:
        raise AssertionError("unexpected application result")


def refused(code, call, *args, uncertain=False, **kwargs):
    try:
        call(*args, **kwargs)
    except Error as error:
        require((error.code, error.may_have_changed) == (code, uncertain))
    else:
        raise AssertionError(f"expected {code}")


def summary(checkpoint):
    fields = asdict(checkpoint)
    fields["commitment"] = checkpoint.commitment.hex()
    fields["gaps"] = [list(pair) for pair in checkpoint.gaps]
    return fields


def record(row):
    return Record(bytes.fromhex(row["document"]), bytes.fromhex(row["package"]))


class Batch:
    def __init__(self, service, readers, save, load):
        self.service, self.readers = service, readers
        self.save, self.load = save, load
        v = service.verifier
        save("scope", dict(key=v.key.hex(), app=v.app.hex(), context=v.context.hex(), revision=2))

    def checkpoint(self, number):
        return self.service.checkpoint(self.readers[number])

    def genesis(self):
        first, second = self.checkpoint(1), self.checkpoint(2)
        require(first == second and first.count == first.version == 0)
        self.save("genesis", summary(first))

    def plain(self, number):
        doc = number.to_bytes(32, "big")
        self.save(f"note-{number}", doc.hex())
        self.save(f"signature-{number}", self.service.plain(doc).hex())

    def publish(self, k, number, *, lose=False):
        doc = number.to_bytes(32, "big")
        self.save(f"input-{k}", doc.hex())
        if lose:
            refused("uncertain", self.service.publish, k, doc, uncertain=True)
        else:
            self.save(f"published-{k}", self.service.publish(k, doc).hex())
        row = self.service.read(k)
        require(row is not None)
        item = Record(doc, row.package)
        require(self.service.verifier.inspect(item).index == k)
        if not lose:
            require(row.package.hex() == self.load(f"published-{k}"))
        self.save(f"row-{k}", dict(document=doc.hex(), package=row.package.hex(), skip=row.skip.hex()))

    def accept(self, number, k, *, bridge=None):
        row = self.load(f"row-{k}")
        item, reader = record(row), self.readers[number]
        if bridge is not None:
            before = self.checkpoint(number)
            refused("incomplete", self.service.receive, reader, item, bridge, require_full=True)
            require(self.checkpoint(number) == before)
        verdict = self.service.receive(reader, item, bridge, require_full=bridge is None)
        require(verdict == ("linked" if bridge is None else "bridged"))
        self.save(f"reader-{number}-{k}", dict(row, bridge=bridge.hex() if bridge else None))

    def heads(self, *, reopening=False):
        full, partial = self.checkpoint(1), self.checkpoint(2)
        require((full.count, full.commitment, full.next_ordinal) ==
                (partial.count, partial.commitment, partial.next_ordinal))
        require(full.complete and full.verified_prefix == 3)
        require(partial.verified_prefix == 1 and partial.gaps == ((1, 2),))
        for number, checkpoint in enumerate((full, partial), 1):
            if reopening:
                require(summary(checkpoint) == self.load(f"head-{number}"))
            else:
                self.save(f"head-{number}", summary(checkpoint))

    def first(self):
        self.plain(0)
        for k in range(3):
            self.publish(k, k + 1, lose=k == 2)
            self.accept(1, k)
        self.accept(2, 0)
        self.accept(2, 2, bridge=bytes.fromhex(self.load("row-1")["skip"]))
        self.heads()

    def retry(self):
        saved = self.load("row-2")
        doc = bytes.fromhex(self.load("input-2"))
        row = self.service.read(2)
        require(row is not None and row.package.hex() == saved["package"]
                and row.skip.hex() == saved["skip"])
        package = self.service.publish(2, doc)
        require(package == row.package)
        self.save("published-2", package.hex())
        refused("conflict", self.service.publish, 2, doc[:-1] + bytes([doc[-1] ^ 1]))

    def successor(self, start):
        self.plain(start)
        self.publish(0, start + 1)
        for number in (1, 2):
            self.accept(number, 0)
            cp = self.checkpoint(number)
            require(cp.count == cp.verified_prefix == 1 and cp.next_ordinal == 2)
            self.save(f"head-{number}", summary(cp))


def audit(verifier, load):
    """Use only the retired pin and exports. Compare each reader's own endpoints."""
    require(load("scope") == dict(key=verifier.key.hex(), app=verifier.app.hex(),
                                  context=verifier.context.hex(), revision=2))
    for n in (0, 4):
        note = bytes.fromhex(load(f"note-{n}"))
        require(note == n.to_bytes(32, "big"))
        require(verifier.verify(note, bytes.fromhex(load(f"signature-{n}"))) == (0, n))
    for number, indexes in ((1, (0, 1, 2)), (2, (0, 2))):
        previous = None
        for k in indexes:
            saved = load(f"reader-{number}-{k}")
            skip = load("row-1")["skip"] if number == 2 and k == 2 else None
            require(saved == dict(load(f"row-{k}"), bridge=skip))
            item = record(saved)
            require(item.package.hex() == load(f"published-{k}"))
            require(item.document.hex() == load(f"input-{k}"))
            endpoint = verifier.inspect(item)
            require(endpoint.index == k and endpoint.ordinal == k + 1)
            if previous is not None:
                bridge = bytes.fromhex(saved["bridge"]) if saved["bridge"] else None
                require(verifier.compare(previous, item, bridge) == "agree")
            previous = item
        require(endpoint.after.hex() == load(f"head-{number}")["commitment"])
