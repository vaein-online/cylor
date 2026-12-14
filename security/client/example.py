"""A fresh application and compact reader. Run with make -C security client."""
from cylor_v1 import Reader, Record, Service, Verifier


CONTEXT = b"example"
APP = b"journal\x00v2"


def online(service: Service, reader: Reader):
    # This application keeps its original bytes, including empty and binary data.
    note = bytes(4)
    documents = [b"", b"entry\x00one", b"\xfftwo"]
    signature = service.plain(note)
    records = [Record(doc, service.publish(k, doc)) for k, doc in enumerate(documents)]
    middle = service.read(1)
    if middle is None or middle.package != records[1].package:
        raise RuntimeError("missing or changed publication")

    service.receive(reader, records[0], require_full=True)
    service.receive(reader, records[2], middle.skip)
    head = service.checkpoint(reader)
    print(f"reader count {head.count}, verified prefix {head.verified_prefix}, gaps {head.gaps}")
    return note, signature, records, middle.skip


def verify_note(verifier: Verifier, note: bytes, signature: bytes):
    address = verifier.verify(note, signature)
    print(f"offline address {address}")
    return address


def check_history(verifier: Verifier, records: list[Record], skip: bytes):
    endpoint = verifier.inspect(records[2])
    verdict = verifier.compare(records[0], records[2], skip)
    print(f"endpoint {endpoint.index}, comparison {verdict}")
    return endpoint, verdict
