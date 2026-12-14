"""Untimed probes for the PostgreSQL receive path in temporary Lean trees."""


def replace(path, anchor, replacement):
    source = path.read_text()
    if source.count(anchor) != 1:
        raise ValueError(f"expected one {anchor!r} in {path.name}")
    path.write_text(source.replace(anchor, replacement))


def instrument(pg, baseline):
    """Observe the real request, verified decision, INSERT and readback.

    Only the old service decodes to lists before packing. Name those two
    operands so the probe can sample between those operations.
    """
    def before(file, anchor, phase, condition=""):
        indent = anchor[:len(anchor) - len(anchor.lstrip())]
        replace(pg / file, anchor, f'{indent}{condition}sampleMemory "{phase}"\n{anchor}')

    replace(pg / "Pg.lean", "import HistoryIO", "import HistoryIO\nimport MemoryProbe")
    before("ServiceIO.lean", "      let words := (← line connection", "start", "if !fromSupervisor then ")
    before("ServiceIO.lean", "      let delivery : Reader.Delivery", "request")
    if baseline:
        replace(pg / "ServiceIO.lean",
                "      let record : Reader.Record := .ofBytes (← document doc) (← bytes package)",
                """      let docBytes ← document doc
      let packageBytes ← bytes package
      sampleMemory "decoded"
      let record : Reader.Record := .ofBytes docBytes packageBytes""")
    before("ServiceIO.lean", "      return reply (← A.receive", "packed")
    before("CylorService.lean", "    let result ← Reader.receiveM", "admitted")
    before("CylorService.lean", "    trail.modify ({ · with decided := some result })", "verified")
    before("CylorPostgres.lean", '        let back ← v.db.one ("INSERT INTO cylor.reader_record', "update")
    before("Pg.lean", "  let rows ← db.exec sql params\n  if h : rows.size = 1", "encoded",
           'if sql.startsWith "INSERT INTO cylor.reader_record" then ')
    before("CylorPostgres.lean", "        unless (← signed back 0) == record", "insert")
    before("CylorPostgres.lean", "        if gaps == before.gaps + 1", "readback")
    before("ServiceIO.lean", "    try send connection", "commit", "if !fromSupervisor then ")


def boundaries(baseline):
    return (["start", "request"] + (["decoded"] if baseline else []) +
            ["packed", "admitted", "verified", "update", "encoded", "insert", "readback", "commit"])


def samples(service, baseline):
    result = {}
    for expected in boundaries(baseline):
        phase, _, rss, peak = service.reply().split()
        assert phase == expected, (phase, expected)
        result[phase] = dict(rss_kib=int(rss), peak_kib=int(peak))
    return result
