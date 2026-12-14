/-
Contract suite shared by the simulation and future integration drivers.
The port is privileged test instrumentation for disposable roots only.
-/
import Cylor.Backend

namespace BackendTests

open Cylor Cylor.Backend
open Cylor.Publisher (Write Job)

structure Port where
  key : ReaderKey
  hash : Bytes → IO Bytes
  -- All primitive entries since the previous barrier, including failed calls.
  run : Event → IO (Report × List Allocator.Call)
  branch : IO Allocator.Branch
  -- Observe the private result at the return barrier, before finish.
  record : IO Bytes
  close : IO Unit

abbrev Start := Wire.Profile → Bool → IO Port

def app : Bytes := [65, 0]
def first : Owner := ⟨1, 0⟩

private def ack := Write.acknowledged
private def trusted : Evidence := ⟨true, true, true, true⟩
private def refused := Report.publisher .refused
private def stopped := Report.publisher .stopped
private def plain : Job := .plain ⟨[1], [2]⟩

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"backend contract: {label}"

private def expect (p : Port) (label : String) (event : Event) (want : Report) : IO Unit := do
  let (got, entries) ← p.run event
  let expected := match want with
    | .publisher (.invoked call) => [call]
    | _ => []
  check s!"{label}: unexpected XMSS trace {repr entries}" (entries == expected)
  unless got == want do
    throw <| IO.userError s!"{label}: expected {repr want}, got {repr got}"

private def ask (p : Port) (who : Owner) (a : Action) (out : Report) : IO Unit :=
  expect p s!"owner {repr who}, expected {repr out}" (.request who a) out

private def resume (p : Port) (owner : Owner) : IO Owner := do
  let next := { owner with generation := owner.generation + 1 }
  expect p "restart" (.recover trusted ack) (.owner next)
  return next

private def reserve (p : Port) (o : Owner) (job : Job) (a : List Nat)
    (burn : Allocator.Branch) : IO Unit := do
  ask p o (.submit job ack) (.publisher (.reserved a))
  check s!"burn before XMSS at {a}" ((← p.branch) == burn)

private def enter (p : Port) (o : Owner) (call : Allocator.Call) : IO Unit :=
  ask p o .enter (.publisher (.invoked call))

private def complete (p : Port) (o : Owner) : IO Bytes := do
  let record ← p.record
  ask p o (.returned record) .withheld
  return record

private def handoff (p : Port) : IO Unit := do
  let o := first
  let next : Owner := ⟨2, 1⟩
  let change := Event.handoff o 2 ack
  ask p o .enter refused
  reserve p o plain [0] (.next 1)
  expect p "pending handoff" change .busy
  ask p o (.submit plain ack) refused
  ask p next .enter refused
  enter p o ⟨[0], some ⟨[1], [2]⟩⟩
  ask p o .enter refused
  expect p "restart cannot bypass drain" (.recover trusted ack) refused
  ask p o (.finish ack) refused
  expect p "call has not returned" change .busy
  let record ← complete p o
  expect p "result still held" change .busy
  ask p o (.finish ack) (.publisher (.plain (0 :: record)))
  expect p "drained" change (.owner next)
  expect p "replayed handoff" change refused
  reserve p next plain [1] (.next 2)
  for stale in [o, ⟨1, 1⟩, ⟨2, 0⟩] do
    ask p stale .enter refused
  enter p next ⟨[1], some ⟨[1], [2]⟩⟩
  ask p o (.returned record) refused
  expect p "isolated during call" .interrupt stopped
  for facts in [{ trusted with signerFenced := false }, { trusted with primaryExclusive := false },
                { trusted with identityMatches := false }, { trusted with latest := false }] do
    expect p "unsafe recovery" (.recover facts ack) stopped
    expect p "cannot promote" (.handoff next 3 ack) refused
    ask p next (.submit plain ack) refused
    ask p next .enter refused
    ask p next (.returned record) refused
    ask p next (.finish ack) refused
    ask p next .deliver refused
    ask p next (.read app 0) refused
    ask p next (.load p.key) refused
  let current ← resume p next
  reserve p current plain [2] (.next 3)
  ask p next .enter refused
  enter p current ⟨[2], some ⟨[1], [2]⟩⟩
  let _ ← complete p current
  ask p next (.finish ack) refused
  expect p "unknown allocation boundary" .interrupt stopped
  expect p "retire" .retire .retired
  for e in [Event.recover trusted ack, .handoff current 1 ack, .request current .enter,
            .request current (.submit plain ack), .interrupt] do
    expect p "retirement is permanent" e .retired

private def ambiguous (p : Port) (persisted : Bool) : IO Unit := do
  let w := Write.uncertain persisted
  expect p "ambiguous handoff" (.handoff first 2 w) stopped
  ask p first (.submit plain ack) refused
  ask p ⟨2, 1⟩ (.submit plain ack) refused
  expect p "ambiguous restart" (.recover trusted w) stopped
  let o ← resume p (if persisted then ⟨2, 2⟩ else first)
  ask p o (.submit plain w) stopped
  ask p o .enter refused
  let o ← resume p o
  let i := if persisted then 1 else 0
  reserve p o plain [i] (.next (i+1))
  enter p o ⟨[i], none⟩
  let cert ← complete p o
  ask p o (.finish w) stopped
  ask p o (.finish ack) refused
  let o ← resume p o
  if persisted then
    check "atomic install" ((← p.branch) == .active i cert (.next 0))
    reserve p o plain [i, 0] (.active i cert (.next 1))
    enter p o ⟨[i, 0], some ⟨[1], [2]⟩⟩
    let msg ← complete p o
    ask p o (.finish ack) (.publisher (.plain (0x10 :: (cert ++ msg))))
  else
    reserve p o plain [i+1] (.next (i+2))

/-- A parent activation that nothing interrupts. The same document goes
on to the first position of the child, and the child serves the next one. -/
private def activation (p : Port) : IO Unit := do
  let o := first
  reserve p o plain [0] (.next 1)
  enter p o ⟨[0], none⟩
  let cert ← complete p o
  ask p o (.finish ack) (.publisher .activated)
  check "atomic install" ((← p.branch) == .active 0 cert (.next 0))
  reserve p o plain [0, 0] (.active 0 cert (.next 1))
  enter p o ⟨[0, 0], some ⟨[1], [2]⟩⟩
  let msg ← complete p o
  ask p o (.finish ack) (.publisher (.plain (0x10 :: (cert ++ msg))))
  reserve p o plain [0, 1] (.active 0 cert (.next 2))
  enter p o ⟨[0, 1], some ⟨[1], [2]⟩⟩
  let next ← complete p o
  ask p o (.finish ack) (.publisher (.plain (0x10 :: (cert ++ next))))

private def publication (p : Port) (persisted : Bool) : IO Unit := do
  let job := Job.publish app 0 [9]
  let before ← p.hash (F Publisher.initLabel [p.key.root, app])
  let context := F History.messageLabel [app, be 48 0, before]
  let digest ← p.hash (F History.documentLabel [p.key.root, context, [9]])
  let call := fun i => Allocator.Call.mk [i] (some ⟨context, [9]⟩)
  ask p first (.submit (.publish app 1 [9]) ack) refused
  reserve p first job [0] (.next 1)
  enter p first (call 0)
  let bytes ← complete p first
  ask p first .deliver refused
  ask p first (.finish (.uncertain persisted)) stopped
  ask p first .deliver refused
  ask p first (.submit job ack) refused
  let o ← resume p first
  let (o, record) ← if persisted then pure (o, bytes) else do
    ask p o (.read app 0) (.publisher (.recovered none))
    reserve p o job [1] (.next 2)
    enter p o (call 1)
    let msg ← complete p o
    ask p o (.finish ack) (.publisher .committed)
    expect p "undelivered package" (.handoff o 2 ack) .busy
    expect p "lost delivery" .interrupt stopped
    pure (← resume p o, msg)
  let i := if persisted then 0 else 1
  let package := be 48 0 ++ before ++ (0 :: record)
  let skip := pathEnc [i] ++ digest
  ask p o (.read app 0) (.publisher (.recovered (some (package, skip))))
  ask p o (.submit job ack) (.publisher (.published app 0 package))
  ask p o (.submit (.publish app 0 [8]) ack) (.publisher .conflict)
  let head ← p.hash (F History.stepLabel [p.key.root, pathEnc [i], context, digest])
  reserve p o (.publish app 1 [10]) [i+1] (.next (i+2))
  enter p o ⟨[i+1], some ⟨F History.messageLabel [app, be 48 1, head], [10]⟩⟩
  let next ← complete p o
  ask p o (.finish ack) (.publisher .committed)
  ask p o .deliver (.publisher (.published app 1 (be 48 1 ++ head ++ (0 :: next))))
  ask p o (.submit job ack) (.publisher (.published app 0 package))
  reserve p o plain [i+2] (.next (i+3))
  expect p "uncertain restore" .interrupt stopped
  expect p "unknown allocation boundary" (.recover { trusted with latest := false } ack) stopped
  ask p o (.read app 0) refused
  ask p o (.submit job ack) refused

private def exhaust (p : Port) : IO Unit := do
  let mut o := first
  for i in [:511] do
    reserve p o plain [i] (.next (i+1))
    expect p "interrupted reservation" .interrupt stopped
    o ← resume p o
  let job := Job.publish app 0 [9]
  let before ← p.hash (F Publisher.initLabel [p.key.root, app])
  let context := F History.messageLabel [app, be 48 0, before]
  reserve p o job [511] (.next 512)
  enter p o ⟨[511], some ⟨context, [9]⟩⟩
  let record ← complete p o
  let delivered := Report.publisher (.published app 0 (be 48 0 ++ before ++ (0 :: record)))
  ask p o (.finish ack) (.publisher .committed)
  ask p o .deliver delivered
  expect p "restart exhausted root" .interrupt stopped
  o ← resume p o
  ask p o (.submit plain ack) (.publisher .exhausted)
  ask p o (.submit job ack) delivered
  ask p o (.submit (.publish app 0 [8]) ack) (.publisher .conflict)

-- Synthetic outputs at the verifier/storage boundary, never untrusted input.
private def endpoint (k : Nat) : Signed :=
  ⟨k, k+1, be 64 k, .ofBytes (be 4 k) (be 48 k ++ [42])⟩

private def reader (p : Port) (persisted : Bool) : IO Unit := do
  let key := p.key
  let genesis ← p.hash (F Publisher.initLabel [key.root, key.app])
  let c0 : Checkpoint := ⟨0, 0, genesis, none, none, [], [], []⟩
  let firstLink := Change.accept .linked (endpoint 0) true
  let bridge := Change.accept .bridged (endpoint 3) false
  let later := Change.accept .linked (endpoint 4) false
  for wrong in [{ key with reader := key.reader+1 }, { key with app := [65] },
                { key with root := [] }, { key with revision := 1 },
                { key with archive := !key.archive }] do
    ask p first (.load wrong) refused
    ask p first (.save wrong 0 firstLink ack) refused
  ask p first (.load key) (.loaded c0)
  ask p first (.save key 0 firstLink ack) (.saved 1)
  let c1 : Checkpoint := ⟨1, 1, (endpoint 0).commitment, some 1, none, [], [endpoint 0], []⟩
  ask p first (.save key 1 (.accept .adopted (endpoint 3) false) ack) refused
  ask p first (.save key 1 (.accept .bridged (endpoint 3) true) ack) refused
  ask p first (.save key 1 (.accept .linked (endpoint 0) false) ack) refused
  ask p first (.load key) (.loaded c1)
  let uncertain := Write.uncertain persisted
  ask p first (.save key 1 bridge uncertain) stopped
  ask p first (.load key) refused
  ask p first (.save key 1 bridge ack) refused
  let o ← resume p first
  if !persisted then
    ask p o (.load key) (.loaded c1)
    ask p o (.save key 1 bridge ack) (.saved 2)
  let c2 : Checkpoint := ⟨2, 4, (endpoint 3).commitment, some 4, none, [(1, 3)], [endpoint 3], []⟩
  ask p o (.load key) (.loaded c2)
  ask p o (.save key 1 bridge ack) .staleVersion
  ask p o (.save key 2 (.accept .linked (endpoint 4) true) ack) refused
  ask p o (.save key 2 later ack) (.saved 3)
  let c3 : Checkpoint := ⟨3, 5, (endpoint 4).commitment, some 5, none, [(1, 3)], [endpoint 4], []⟩
  let evidence : Conflict := ⟨endpoint 4, { endpoint 7 with commitment := be 64 99 }, some (Reader.pack [1, 2])⟩
  ask p o (.save key 3 (.conflict evidence) uncertain) stopped
  let o ← resume p o
  if !persisted then
    ask p o (.load key) (.loaded c3)
    ask p o (.save key 3 (.conflict evidence) ack) (.saved 4)
  let c4 := { c3 with version := 4, conflicts := [evidence] }
  ask p o (.load key) (.loaded c4)
  ask p o (.save key 3 later ack) .staleVersion
  expect p "reader freshness unknown" .interrupt stopped
  expect p "no trusted checkpoint" (.recover { trusted with latest := false } ack) stopped
  ask p o (.load key) refused
  ask p o (.save key 4 later ack) refused

private def adoption (p : Port) : IO Unit := do
  let key := p.key
  ask p first (.save key 0 (.accept .adopted (endpoint 2) false) ack) (.saved 1)
  ask p first (.save key 1 (.accept .linked (endpoint 3) true) ack) refused
  ask p first (.save key 1 (.accept .linked (endpoint 3) false) ack) (.saved 2)
  expect p "reopen archive" .interrupt stopped
  let o ← resume p first
  let c : Checkpoint := ⟨2, 4, (endpoint 3).commitment, some 4, some 2, [],
    [endpoint 3, endpoint 2], []⟩
  ask p o (.load key) (.loaded c)

private def scenario (start : Start) (code : Byte) (archive : Bool) (test : Port → IO Unit) :
    IO Unit := do
  let p ← start (.ofByte code) archive
  try
    check "reader provisioning" (p.key.root.length == 64 && p.key.app == app &&
      p.key.archive == archive && p.key.revision == 2)
    test p
  finally
    p.close

def suite (start : Start) : IO Unit := do
  scenario start 0 false handoff
  scenario start 0x10 false activation
  for persisted in [false, true] do
    scenario start 0x10 false (ambiguous · persisted)
    scenario start 0 false (publication · persisted)
    scenario start 0 false (reader · persisted)
  scenario start 0 true adoption
  scenario start 0 false exhaust

end BackendTests
