/- Linux only. The phase benchmark substitutes this entry point in two
temporary builds. No hooks run in the timed services. -/
import ServiceIO
import MemoryProbe

open Cylor Cylor.ServiceIO

def main (args : List String) : IO Unit := do
  let records ← IO.mkRef false
  let pending ← IO.mkRef 0
  let loaded ← IO.mkRef false
  let split ← IO.mkRef false
  let wrap (db : Pg.Db) : Pg.Db := { db with
    exec := fun sql params => do
      if sql.startsWith "DECLARE " && (sql.splitOn " FROM cylor.reader_record ").length == 2 then
        records.set true
        sampleMemory "start"
      if ← records.get then
        let count ← pending.swap 0
        if count > 0 then sampleMemory "decoded" count
      let rows ← db.exec sql params
      if ← records.get then
        if sql.startsWith "FETCH " && !rows.isEmpty then
          sampleMemory "fetch" rows.size
          pending.set rows.size
          -- One extra run isolates the two old conversions on the same
          -- first document. Keep this replay out of both ordinary loads.
          if ← split.swap false then
            let doc ← Pg.cellBytes rows[0]! 3
            sampleMemory "unhex"
            let packed := Reader.pack doc
            sampleMemory "pack" packed.data.size
        if sql.startsWith "CLOSE " then
          records.set false
          loaded.set true
      return rows
    rollback := do
      db.rollback
      if ← loaded.swap false then sampleMemory "loaded" }
  let also : List String → Option (IO String)
    | ["split"] => some do split.set true; return "armed"
    | ["finish"] => some do sampleMemory "verified"; return "done"
    | _ => none
  ServiceIO.main args {} wrap also
