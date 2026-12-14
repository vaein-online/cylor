"""Independent files for the disposable PostgreSQL drill. One supervised writer.

The trusted tip is read afresh, outside both PGDATA and the signer directory.
Its survival and freshness are assumptions. The hash chain cannot supply them.
"""
from dataclasses import dataclass
from hashlib import sha3_512
import json
import os


# schema.sql order and primary keys. A single SELECT sees one snapshot. PostgreSQL
# emits the columns of each composite in definition order, bytea as hex, and
# cylor.nat (scale zero) as an exact integer. Keep empty tables in the digest.
TABLES = dict(meta="only_row", root="root_id", branch="root_id, level",
              application="app_id", publication="app_id, k", reader="root_id, reader_id",
              reader_record="root_id, reader_id, seq", reader_gap="root_id, reader_id, seq",
              reader_conflict="root_id, reader_id, seq")
SNAPSHOT = "SELECT json_build_object(" + ", ".join(
    f"'{table}', (SELECT coalesce(json_agg(t ORDER BY {order}), '[]') FROM cylor.{table} t)"
    for table, order in TABLES.items()) + ")"


def snapshot(cluster):
    raw = cluster.run("psql", "-XAtqw", "-v", "ON_ERROR_STOP=1", cluster.conninfo("postgres"),
                      "-c", "BEGIN READ ONLY; SET LOCAL bytea_output = 'hex'; " + SNAPSHOT)
    return json.loads(raw)


def encode(value):
    return json.dumps(value, separators=(",", ":")).encode("ascii")


def digest(data):
    return sha3_512(data).hexdigest()


def boundary(rows, mark):
    root, = rows["root"]
    return dict(principal=root["principal"], generation=root["generation"],
                version=root["version"], mark=list(mark), state=digest(encode(rows)))


def save(path, value):
    """Install one flushed record. Fail the run on any uncertain write."""
    temp = path.with_suffix(".new")
    with temp.open("xb") as out:
        out.write(encode(value))
        out.flush()
        os.fsync(out.fileno())
    temp.replace(path)
    directory = os.open(path.parent, os.O_DIRECTORY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def load(path):
    return json.loads(path.read_bytes())


@dataclass(frozen=True)
class Tip:
    sequence: int
    link: str
    pending: str | None
    last: dict | None


class Journal:
    """BEGIN authorizes one dispatch. Only its live caller can finish it."""

    def __init__(self, directory):
        self.log = directory / "requests"
        self.head = directory / "tip"
        self.enrolment = directory / "installation"

    def enrol(self, installation):
        self.log.touch(exist_ok=False)
        save(self.enrolment, installation)
        save(self.head, digest(encode(installation)))

    def read(self):
        tip = Tip(0, digest(self.enrolment.read_bytes()), None, None)
        with self.log.open("rb") as stream:
            for row in stream:
                event = json.loads(row)
                if event["previous"] != tip.link or not row.endswith(b"\n"):
                    raise ValueError("broken chain")
                if tip.pending is None:
                    seq = tip.sequence + 1
                    if event["phase"] != "BEGIN" or event["seq"] != seq or not event["op"]:
                        raise ValueError("missing BEGIN")
                    tip = Tip(seq, digest(row), event["op"], tip.last)
                else:
                    if (event["phase"] != "END" or event["seq"] != tip.sequence
                            or event["op"] != tip.pending):
                        raise ValueError("missing END")
                    tip = Tip(tip.sequence, digest(row), None, event["boundary"])
        if load(self.head) != tip.link:
            raise ValueError("stale or uncertain tip")
        return tip

    def append(self, tip, **event):
        row = encode(dict(previous=tip.link, **event)) + b"\n"
        with self.log.open("ab") as out:
            out.write(row)
            out.flush()
            os.fsync(out.fileno())
        save(self.head, digest(row))
        return self.read()

    def begin(self, operation, before):
        tip = self.read()
        if tip.pending or tip.last != before or (before is None) != (operation == "create"):
            raise ValueError("no matching closed boundary")
        opened = self.append(tip, phase="BEGIN", seq=tip.sequence + 1, op=operation)

        def finish(after):
            if self.read() != opened or after["mark"] != [after["generation"], after["version"]]:
                raise ValueError("cannot confirm request")
            self.append(opened, phase="END", seq=opened.sequence, op=operation, boundary=after)

        return finish
