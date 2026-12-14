/- Linux only. Imported by the temporary benchmark builds. -/
import HistoryIO

namespace Cylor

def sampleMemory (phase : String) (n := 0) : IO Unit := do
  let lines := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
  let kib (name : String) : IO Nat := do
    let some line := lines.find? (·.startsWith name) | throw <| IO.userError name
    HistoryIO.number ((line.drop name.length).trim.takeWhile Char.isDigit)
  let out ← IO.getStdout
  out.putStrLn s!"{phase} {n} {← kib "VmRSS:"} {← kib "VmHWM:"}"
  out.flush
  -- Linux clear_refs 5 resets just this process's high-water mark.
  IO.FS.writeFile "/proc/self/clear_refs" "5"

end Cylor
