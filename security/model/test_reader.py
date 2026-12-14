"""Differential replay of the Lean reader and the local SQLite reference."""

import multiprocessing
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import cylor
import history
from history import HEADER, History, Record
from history_store import Reader
from test_history import HistoryTest as Example


def bridge_text(data):
    return "-" if data is None else "x" + data.hex()


class Replay:
    def __init__(self, directory):
        self.root = directory
        self.records = {}
        self.hashes = {}
        self.commands = []
        self.expected = []
        with patch.object(history, "H", self.digest):
            self.h = History(Example.h.pk, Example.h.app)

    def digest(self, frame):
        self.hashes[frame] = result = cylor.sha3_512(frame)
        return result

    def create(self, archive):
        self.db = self.root / f"store-{len(self.commands)}"
        self.reader = Reader(self.db, self.h, create=True, archive=archive)
        self.observe("create archive" if archive else "create compact", "created")

    def reopen(self):
        archive = self.reader.archive
        self.reader.db.close()
        self.reader = Reader(self.db, self.h, archive=archive)
        self.observe("reopen", "reopened")

    def observe(self, command, status):
        r = self.reader
        cp = r.checkpoint()
        h = cp.head
        start = "-" if cp.adopted_at is None else str(cp.adopted_at)
        gaps = [f"gap:{a}-{b}" for a, b in cp.skipped]
        retained = r.db.execute(
            "SELECT document, package FROM accepted WHERE package IS NOT NULL ORDER BY k DESC")
        kept = ["kept:" + self.records[Record(*row)] for row in retained]
        conflicts = [f"conflict:{self.records[a]}:{self.records[b]}:{bridge_text(proof)}"
                     for a, b, proof in r.conflicts()]
        self.commands.append(command)
        self.expected.append(" ".join([status, str(h.count), h.commitment.hex(), str(h.ordinal+1),
                                       start, str(cp.verified_prefix), str(cp.complete).lower(),
                                       *gaps, *kept, *conflicts]))

    def receive(self, record, bridge=None, *, adopt=False, full=False):
        name = self.records.setdefault(record, f"record-{len(self.records)}")
        try:
            status = self.reader.receive(record, bridge, adopt=adopt, require_full=full)
        except ValueError as error:
            if not adopt or "only a fresh reader" not in str(error):
                raise
            status = "adoption_error"
        self.observe(f"receive {name} {bridge_text(bridge)} {int(adopt)} {int(full)}", status)

    def fixtures(self):
        # Only the raw v3 verifier supplies signature outcomes. Include
        # valid signatures with wrong genesis or impossible logical index.
        h = self.h
        (self.root / "pk").write_bytes(h.pk)
        with (self.root / "records").open("w") as manifest:
            for record, name in self.records.items():
                m, p = record.document, record.package
                (self.root / name).write_bytes(p)
                k, before = int.from_bytes(p[:48], "big"), p[48:HEADER]
                x = h.context(k, before)
                a = cylor.verify(h.pk, x, m, p[HEADER:])
                if a is not None:
                    h.step(cylor.path(a), x, h.digest(x, m))
                print(name, m.hex(), "-" if a is None else h.ordinal(a), file=manifest)
        with (self.root / "cases").open("w") as cases:
            for frame, digest in self.hashes.items():
                print("hash", frame.hex(), digest.hex(), file=cases)
            print("domain", h.root.hex(), h.app.hex(), file=cases)
            for command in self.commands:
                print(command, file=cases)

    def compare(self, actual):
        if len(actual) != len(self.expected):
            raise ValueError(f"expected {len(self.expected)} observations, got {len(actual)}")
        for i, (want, got) in enumerate(zip(self.expected, actual)):
            if want != got:
                raise ValueError(f"step {i} {self.commands[i]}\nPython {want}\nLean   {got}")


def intervals(t, archive):
    for k, row in enumerate(Example.rows):
        for n in range(k + 1):
            t.create(archive)
            for prior in Example.rows[:n]:
                t.receive(prior, full=True)
            t.reopen()
            bridge = b"".join(Example.skips[n:k])
            if n < k:
                t.receive(row)
                t.receive(row, bridge, full=True)
            t.receive(row, bridge)
            t.reopen()
            t.receive(row)  # latest record, even in compact mode
            if n < k:
                t.receive(Example.rows[n])  # unchecked, even in archive mode
            if k < 6:
                t.receive(Example.rows[k+1], full=True)
                if n < k:
                    t.receive(Example.rows[k+1])
            t.reader.db.close()


def special_cases(t, archive):
    rows, skips = Example.rows, Example.skips
    t.create(archive)
    t.receive(rows[0], adopt=True)
    t.receive(rows[1], b"", adopt=True)
    t.receive(rows[1], adopt=True, full=True)
    t.receive(rows[1], adopt=True)
    t.receive(rows[3], adopt=True)
    t.receive(rows[3], skips[2])
    t.receive(rows[5], skips[4])
    t.reopen()
    t.receive(rows[6], full=True)
    t.receive(rows[6])
    t.receive(rows[0])
    t.receive(rows[1])
    t.receive(rows[4])
    t.reopen()
    t.reader.db.close()

    t.create(archive)
    m, p = rows[6].document, rows[6].package
    for bad in (Example.wrong_init, Example.impossible, Example.legacy, Record(m, p[:-1]),
                Record(m, p+b"!"), Record(m+b"!", p)):
        t.receive(bad, adopt=True)
    lower = t.h.inspect(Example.lower).skip
    t.receive(Example.next8, b"".join(skips) + lower)  # authenticated disorder from genesis
    t.receive(rows[0], skips[0])
    for row in rows[:4]:
        t.receive(row)
    t.receive(Example.other3)
    t.receive(Example.other4, skips[4])
    good = skips[4] + skips[5]
    for malformed in (b"", good[:-1], good+b"!", cylor.U32(t.h.width)+good[4:]):
        t.receive(rows[6], malformed)
    t.receive(rows[6], skips[5]+skips[4])
    t.receive(rows[6], good)
    t.reopen()
    t.receive(Example.other3)  # conflict only if archived
    t.receive(rows[3])
    t.receive(Example.next8)
    t.receive(Example.next8, lower)
    t.receive(Example.too_close, b"!")
    t.receive(Example.lower)
    t.reopen()
    for evidence in t.reader.conflicts():
        if t.h.compare(*evidence) != "conflict":
            raise AssertionError("conflict evidence did not replay")
    t.reader.db.close()


def test_reader():
    Example.setUpClass()
    with TemporaryDirectory() as tmp:
        t = Replay(Path(tmp))
        with patch.object(history, "H", t.digest):
            for archive in (False, True):
                intervals(t, archive)
                special_cases(t, archive)
            t.fixtures()
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "CheckReader.lean", tmp],
            cwd=Path(__file__).resolve().parents[1] / "lean",
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise SystemExit(result.stdout[-3000:] or f"Lean exited {result.returncode}")
        lines = result.stdout.splitlines()
        t.compare(lines)
        # A missing range or silently upgraded checkpoint must fail comparison.
        i = next(i for i, line in enumerate(lines) if line.startswith("reopened ") and "gap:" in line)
        for altered in (lines[i].replace("false", "true"), lines[i].replace("gap:", "lost:")):
            changed = lines.copy()
            changed[i] = altered
            try:
                t.compare(changed)
            except ValueError:
                continue
            raise AssertionError("comparator missed changed coverage on restart")
        print(f"PASS  reader: all 28 intervals in compact and archive mode, "
              f"{len(lines)} observations including {t.commands.count('reopen')} reopens")


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    test_reader()
