"""Replay the public history example and compare Lean with the SQLite reader."""
import multiprocessing
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cylor import B, U32, path, sha3_512, verify
from history import HEADER, Record, index
from history_store import Reader
import test_history


EXE = Path(__file__).resolve().parents[1] / "lean/crypto/.lake/build/bin/checkBridge"


def opening(example, start, positions, end, document):
    """Sign just the endpoint. The intervening claims need no signatures."""
    h = example.h
    c = example.heads[start].commitment
    entries = []
    for k, pos in enumerate(positions, start):
        address = path((0, *divmod(pos, h.width)))
        digest = sha3_512(document + index(k))
        entries.append(address + digest)
        c = h.step(address, h.context(k, c), digest)
    k = start + len(entries)
    sig = example.signer.sign_at((0, 1, end), h.context(k, c), document)
    return Record(document, index(k) + c + sig), b"".join(entries)


def cases(t):
    rows, skips = t.rows, t.skips
    for k, row in enumerate(rows):
        for n in range(k + 1):
            left = rows[n-1] if n else None
            yield f"interval-{n}-{k}", left, row, b"".join(skips[n:k])

    a, b, c = rows[3], rows[4], rows[6]
    good = skips[4] + skips[5]
    yield "same", a, a, None
    yield "same-extra", c, c, b"!"
    yield "alternate", a, t.other3, good
    yield "direct", a, b, None
    yield "direct-extra", a, b, good
    yield "different-parent", a, t.other4, None
    yield "parent-before-framing", a, t.other4, b"!"
    yield "space", c, t.too_close, None
    yield "space-before-framing", c, t.too_close, b"!"
    yield "decrease", c, t.lower, good
    yield "missing", a, c, None
    yield "fresh", None, c, None
    yield "different-history", t.other3, c, good
    yield "wrong-order", a, c, skips[5] + skips[4]
    yield "wrong-digest", a, c, good[:-1] + bytes([good[-1] ^ 1])
    for name, data in [
        ("empty", b""), ("short", good[:-1]), ("missing-entry", skips[4]),
        ("trailing", good+b"!"), ("extra-entry", good+skips[6]),
        ("digit", U32(t.h.width)+good[4:]),
        ("late-digit", skips[4]+skips[5][:8]+U32(t.h.width)+skips[5][12:]),
    ]:
        yield name, a, c, data

    lower = t.h.inspect(t.lower).skip
    yield "order-missing", c, t.next8, None
    yield "order-first", c, t.next8, lower
    yield "order-genesis", None, t.next8, b"".join(skips) + lower
    for name, positions, end in [
        ("order-middle", [2053, 2052], 9),
        ("order-repeat", [2053, 2053], 10),
        ("order-last", [2059], 11),
    ]:
        right, data = opening(t, 7, positions, end, name.encode())
        yield name, c, right, data
        yield name+"-unconfirmed", c, right, data[:-1] + bytes([data[-1] ^ 1])
    right, data = opening(t, 1, range(1, 2049), 12, b"long")
    yield "long", rows[0], right, data

    m, pkg = c.document, c.package
    for name, row in [
        ("legacy", t.legacy), ("wrong-init", t.wrong_init), ("impossible", t.impossible),
        ("short-package", Record(m, pkg[:-1])), ("long-package", Record(m, pkg+b"!")),
        ("wrong-document", Record(m+b"!", pkg)), ("changed-index", Record(m, index(4)+pkg[48:])),
        ("changed-parent", Record(m, pkg[:48]+bytes(64)+pkg[HEADER:])),
    ]:
        yield name, a, row, good


def export(directory, h, records, row):
    if row is None:
        return "-"
    if row not in records:
        name = str(len(records))
        records[row] = name
        m, pkg = row.document, row.package
        (directory / f"{name}.doc").write_bytes(m)
        (directory / f"{name}.pkg").write_bytes(pkg)
        # The only authentication input to Lean. Include even the valid v3
        # signatures on an impossible index and an incorrect genesis.
        x = h.context(int.from_bytes(pkg[:48], "big"), pkg[48:HEADER])
        if verify(h.pk, x, m, pkg[HEADER:]) is not None:
            (directory / f"{name}.ctx").write_bytes(x)
    return records[row]


def evidence_bytes(left, right, bridge):
    return (B(left.document) + B(left.package) + B(right.document) + B(right.package) +
            (b"\0" if bridge is None else b"\1" + B(bridge)))


def expected(directory, h, name, left, right, bridge):
    db = directory / f"{name}.db"
    with Reader(db, h, create=True) as reader:
        if left:
            reader.receive(left, adopt=h.inspect(left).k != 0)
            if reader.last != left:
                raise AssertionError(f"{name} could not install checkpoint")
        fields = [name, reader.receive(right, bridge)]
    with Reader(db, h) as reopened:
        evidence = list(reopened.conflicts())
    if left:
        fields += [h.compare(left, right, bridge), h.compare(right, left, bridge)]
    proof = None
    if evidence:
        (item,) = evidence
        fields += [h.compare(*item), h.compare(*item[:2])]
        proof = evidence_bytes(*item)
    try:
        entry = h.inspect(right)
    except ValueError:
        head = None
    else:
        head = index(entry.k) + entry.before + entry.after.commitment + index(entry.after.ordinal)
    return " ".join(fields), head, proof


def check(directory):
    t = test_history.HistoryTest
    t.setUpClass()
    h = t.h
    (directory / "key").write_bytes(h.pk)
    (directory / "app").write_bytes(h.app)
    records, lines, answers = {}, [], {}
    for name, left, right, bridge in cases(t):
        a, b = (export(directory, h, records, row) for row in (left, right))
        if bridge is not None:
            (directory / f"{name}.bridge").write_bytes(bridge)
        lines.append(f"{name} {a} {b}\n")
        answers[name] = expected(directory, h, name, left, right, bridge)
    (directory / "cases").write_text("".join(lines))
    result = subprocess.run([EXE, directory], check=True, stdout=subprocess.PIPE, text=True)
    if (directory / "genesis").read_bytes() != h.genesis.commitment:
        raise AssertionError("genesis mismatch")
    count = 0
    for line, (name, (want, head, proof)) in zip(result.stdout.splitlines(), answers.items(),
                                                strict=True):
        if line != want:
            raise AssertionError(f"expected {want!r}, got {line!r}")
        for suffix, data in [("head", head), ("evidence", proof)]:
            output = directory / f"{name}.{suffix}"
            if (output.read_bytes() if output.exists() else None) != data:
                raise AssertionError(f"{name} {suffix} mismatch")
        count += proof is not None
    print(f"PASS  bridges: {len(answers)} cases including all 28 intervals, "
          f"{count} exact conflict tuples replayed")


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    with TemporaryDirectory() as work:
        check(Path(work))
