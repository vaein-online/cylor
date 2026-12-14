"""One test call to Python v1. The harness supplies the private input on stdin."""
import json
import sys
from dataclasses import asdict

import cylor_v1 as api


def call(q):
    verifier = api.Verifier(executable=q["executable"], key=bytes.fromhex(q["key"]),
                            context=bytes.fromhex(q["context"]), app=bytes.fromhex(q["app"]))
    service = api.Service(verifier=verifier, run_dir=q["run_dir"], principal=q["principal"],
                          generation=q["generation"], token=bytes.fromhex(q["token"]))
    op = q["op"]
    if op == "plain":
        return service.plain(bytes.fromhex(q["document"])).hex()
    if op == "publish":
        return service.publish(q["index"], bytes.fromhex(q["document"])).hex()
    if op == "read":
        row = service.read(q["index"])
        if row is None:
            return None
        if "document" in q:
            verifier.inspect(api.Record(bytes.fromhex(q["document"]), row.package))
        return dict(package=row.package.hex(), skip=row.skip.hex())

    r = q["reader"]
    reader = api.Reader(r["number"], bytes.fromhex(r["token"]), r["mode"])
    if op == "checkpoint":
        cp = service.checkpoint(reader)
        return dict(asdict(cp), commitment=cp.commitment.hex(), complete=cp.complete)
    if op == "receive":
        record = api.Record(bytes.fromhex(q["document"]), bytes.fromhex(q["package"]))
        bridge = None if q["bridge"] is None else bytes.fromhex(q["bridge"])
        return service.receive(reader, record, bridge, adopt=q["adopt"], require_full=q["require_full"])
    raise ValueError("unknown test call")


if __name__ == "__main__":
    try:
        result = dict(ok=call(json.load(sys.stdin)))
    except api.Error as error:
        result = dict(code=error.code, may_have_changed=error.may_have_changed)
    json.dump(result, sys.stdout)
