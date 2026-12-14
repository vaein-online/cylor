/-
One PostgreSQL session and the local sockets of the service. Every value
crosses as text: bytes as lowercase hex, numbers as decimal digits. The
statements, their order and every decision are in the callers.
-/
import HistoryIO

namespace Cylor.Pg

private opaque SessionPointed : NonemptyType
def Session : Type := SessionPointed.type
instance : Nonempty Session := SessionPointed.property

@[extern "cylor_pg_connect"]
private opaque connect (conninfo : @& String) : IO Session
@[extern "cylor_pg_exec"]
private opaque execute (s : @& Session) (sql : @& String) (params : @& Array (Option String)) :
    IO (String × Array (Array (Option String)))
@[extern "cylor_pg_notices"]
private opaque notices (s : @& Session) : IO UInt32
@[extern "cylor_pg_close"]
private opaque disconnect (s : @& Session) : IO Unit

abbrev Rows := Array (Array (Option String))

/-- One session with the primary. A test wraps `commit` to lose an answer.

`commit` returns only when the server answered `COMMIT` and sent no
notice during the transaction. Anything else throws, and the caller then
knows nothing about the outcome. -/
structure Db where
  begin : IO Unit
  exec : String → Array (Option String) → IO Rows
  commit : IO Unit
  rollback : IO Unit
  close : IO Unit

/-- Connect with a libpq connection string. Each transaction asks for a
flushed commit itself, whatever the server's default is. -/
def Db.open (conninfo : String) : IO Db := do
  let s ← connect conninfo
  let run (sql : String) : IO Unit := discard <| execute s sql #[]
  return {
    begin := do
      discard <| notices s
      run "BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE"
      run "SET LOCAL synchronous_commit TO on"
    exec := fun sql params => do return (← execute s sql params).2
    commit := do
      let (tag, _) ← execute s "COMMIT" #[]
      unless tag == "COMMIT" do throw <| IO.userError s!"postgres: commit answered {tag}"
      unless (← notices s) == 0 do throw <| IO.userError "postgres: notice during the transaction"
    rollback := run "ROLLBACK"
    close := disconnect s }

/-! Text values. -/

open HistoryIO (requireSome)

def hex (bytes : Bytes) : Option String := some (HistoryIO.hex bytes)

/-- Emit a text parameter directly from packed storage, without a byte
list or a list containing two characters per byte. -/
def hexPacked (bytes : ByteArray) : String := Id.run do
  let mut out := ""
  for b in bytes do
    out := (out.push (HistoryIO.hexDigit (b.toNat / 16))).push (HistoryIO.hexDigit (b.toNat % 16))
  return out

def nat (n : Nat) : Option String := some (toString n)

def flag (b : Bool) : Option String := some (if b then "true" else "false")

/-- Strict lowercase hex. An empty string is no bytes. -/
def unhex (s : String) : Option Bytes := if s == "-" then none else HistoryIO.unhex s

/-- Decode PostgreSQL's lowercase hex directly into the retained buffer.
The accepted digits are all single-byte UTF-8. -/
def unhexPacked (s : String) : Option ByteArray := do
  let digit (c : UInt8) : Option UInt8 :=
    if 48 ≤ c && c ≤ 57 then some (c - 48)
    else if 97 ≤ c && c ≤ 102 then some (c - 97 + 10)
    else none
  let digits := s.toUTF8
  guard (digits.size % 2 == 0)
  let mut bytes := ByteArray.mkEmpty (digits.size / 2)
  for h : i in [:digits.size / 2] do
    have hi : i < digits.size / 2 := h.2
    let high ← digit (digits.get (2 * i) (by omega))
    let low ← digit (digits.get (2 * i + 1) (by omega))
    bytes := bytes.push (high * 16 + low)
  return bytes

def cell (row : Array (Option String)) (i : Nat) : IO String :=
  requireSome (row[i]?.join) "postgres: missing value"

def cellBytes (row : Array (Option String)) (i : Nat) : IO Bytes := do
  requireSome (unhex (← cell row i)) "postgres: expected hex"

/-- Decimal digits only. A sign, a fraction or an exponent is refused. -/
def cellNat (row : Array (Option String)) (i : Nat) : IO Nat := do
  requireSome (← cell row i).toNat? "postgres: expected a natural number"

def cellFlag (row : Array (Option String)) (i : Nat) : IO Bool := do
  match ← cell row i with
  | "true" => return true
  | "false" => return false
  | _ => throw <| IO.userError "postgres: expected a boolean"

def cellNat? (row : Array (Option String)) (i : Nat) : IO (Option Nat) := do
  match row[i]?.join with
  | none => return none
  | some _ => some <$> cellNat row i

def cellBytes? (row : Array (Option String)) (i : Nat) : IO (Option Bytes) := do
  match row[i]?.join with
  | none => return none
  | some _ => some <$> cellBytes row i

/-- The statement must touch exactly `count` rows. Write statements end in
`RETURNING`, so the rows that come back are the rows that changed. -/
def Db.change (db : Db) (count : Nat) (sql : String) (params : Array (Option String)) :
    IO Unit := do
  let rows ← db.exec sql params
  unless rows.size == count do
    throw <| IO.userError s!"postgres: {rows.size} rows changed where {count} were expected"

/-- Exactly one row. -/
def Db.one (db : Db) (sql : String) (params : Array (Option String)) :
    IO (Array (Option String)) := do
  let rows ← db.exec sql params
  if h : rows.size = 1 then return rows[0] else
    throw <| IO.userError s!"postgres: {rows.size} rows where one was expected"

/-- What a transaction body decides. `abort` writes nothing. -/
inductive Step (α : Type) where
  | commit (answer : α)
  | abort (answer : α)

/-- One transaction. An exception rolls back when it can and goes on to
the caller. An exception from `commit` leaves the outcome unknown. -/
def Db.transaction (db : Db) (body : IO (Step α)) : IO α := do
  db.begin
  let step ← try body catch e => do
    try db.rollback catch _ => pure ()
    throw e
  match step with
  | .abort answer =>
    db.rollback
    return answer
  | .commit answer =>
    db.commit
    return answer

/-! Local sockets. One request line and one reply line per connection. -/

@[extern "cylor_sock_listen"]
opaque listen (path : @& String) (mode : UInt32) : IO UInt32
@[extern "cylor_sock_accept"]
private opaque acceptEither (first second : UInt32) : IO UInt32
@[extern "cylor_sock_peer"]
opaque peer (connection : UInt32) : IO UInt32
@[extern "cylor_sock_uid"]
opaque uid : IO UInt32
@[extern "cylor_sock_line"]
opaque line (connection : UInt32) (limit : UInt32) : IO String
@[extern "cylor_sock_send"]
opaque send (connection : UInt32) (text : @& String) : IO Unit
@[extern "cylor_sock_close"]
opaque hangUp (connection : UInt32) : IO Unit

/-- The next connection on either listener, and whether it came in on
the second one. -/
def accept (first second : UInt32) : IO (UInt32 × Bool) := do
  let answer ← acceptEither first second
  return (answer &&& 0x7fffffff, answer >= 0x80000000)

end Cylor.Pg
