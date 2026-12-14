"""Emit the published inputs and Python v1 outcomes for vectors.rs."""
from dataclasses import replace
from pathlib import Path
import sys

CLIENT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(CLIENT), str(CLIENT.parent / "model")]

import cylor
import cylor_v1 as api
import example
import test_packages
import test_signing
from test_crypto import ROOT_ID


def check(call, expected, *args):
    """Check v1 against the model before passing each case to Rust."""
    v = call.__self__
    try:
        result = call(*args)
    except api.Error as error:
        if error.may_have_changed:
            raise
        result = error.code
    if result != expected:
        raise AssertionError((call.__name__, expected, result))

    if isinstance(result, tuple):
        result = "/".join(map(str, result))
    elif isinstance(result, api.Endpoint):
        result = f"{result.index} {result.before.hex()} {result.after.hex()} {result.ordinal}"
    # Tab-separated hex fields. Empty bytes stay empty and only None is "-".
    fields = [call.__name__, v.key.hex(), v.context.hex(), v.app.hex(), result]
    for arg in args:
        if isinstance(arg, api.Record):
            fields.extend((arg.document.hex(), arg.package.hex()))
        else:
            fields.append("-" if arg is None else arg.hex())
    print(*fields, sep="\t")


def wrong_key(v):
    return replace(v, key=v.key[:-1] + bytes([v.key[-1] ^ 1]))


def detached(executable):
    signer = cylor.Signer(test_signing.MASTER, 0x22)
    v = api.Verifier(executable=executable, key=signer.PK, context=example.CONTEXT, app=b"")
    doc = bytes(4)
    signature = signer.sign(v.context, doc)
    if signer.R != ROOT_ID or cylor.sha512(signature).hex() != test_signing.PUBLISHED:
        raise AssertionError("detached vector changed")
    check(v.verify, (0, 0, 0), doc, signature)
    check(wrong_key(v).verify, "invalid", doc, signature)
    check(replace(v, context=b"").verify, "invalid", doc, signature)
    check(v.verify, "invalid", doc + b"!", signature)
    check(v.verify, "invalid", doc, signature[:-1])


def history(executable):
    t = test_packages.fixture()
    if (t.h.genesis.commitment.hex() != test_packages.C0
            or cylor.sha512(t.rows[0].package).hex() != test_packages.PACKAGE0
            or t.heads[7].commitment.hex() != test_packages.C7):
        raise AssertionError("history vector changed")
    v = api.Verifier(executable=executable, key=t.h.pk, context=b"", app=t.h.app)

    def record(row):
        return api.Record(row.document, row.package)

    rows = list(map(record, t.rows))
    first, second, last = rows[0], rows[1], rows[6]
    for k, row in enumerate(rows):
        head = t.heads[k + 1]
        check(v.inspect, api.Endpoint(k, t.heads[k].commitment, head.commitment, head.ordinal), row)
        check(v.compare, "agree", first, row, b"".join(t.skips[1:k]))
    check(v.compare, "agree", first, second, None)
    check(v.compare, "inconclusive", first, last, None)
    check(v.compare, "inconclusive", first, last, b"")
    check(v.compare, "inconclusive", first, last, b"".join(t.skips[1:6])[:-1])
    check(v.compare, "conflict", rows[3], record(t.other3), None)
    check(v.inspect, "impossible", record(t.impossible))
    check(v.inspect, "invalid", record(t.legacy))
    for wrong in (wrong_key(v), replace(v, app=b"")):
        check(wrong.inspect, "invalid", first)
        check(wrong.compare, "inconclusive", first, second, None)
    for bad in (replace(first, document=first.document + b"!"),
                replace(first, package=first.package[:-1])):
        check(v.inspect, "invalid", bad)
        check(v.compare, "inconclusive", bad, second, None)


if __name__ == "__main__":
    detached(sys.argv[1])
    history(sys.argv[1])
