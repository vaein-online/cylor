/- Two experimental sources of trees for disposable height-10 benchmarks.
Only the standard publisher can reserve, install a certificate or sign. -/
import StoreIO

open Cylor Cylor.Crypto Cylor.Wire Cylor.HistoryIO

private def nodes {n : Nat} (tree : Xmss.Tree n) (out : ByteArray) : ByteArray :=
  match tree with
  | .leaf value => out ++ value.val
  | .branch value l r => nodes r (nodes l (out ++ value.val))

private def decode (data : ByteArray) : (n : Nat) → Nat → Option (Xmss.Tree n)
  | 0, i => do return .leaf (← digest? (data.extract i (i + 64)))
  | n+1, i => do
    let value ← digest? (data.extract i (i + 64))
    return .branch value (← decode data n (i + 64)) (← decode data n (i + 64 * 2^(n+1)))

variable {p : Profile}

/-- One replaceable file per level and block number in a private scratch
directory. Only a tag and the public Merkle nodes cross the file boundary.
Recompute the authentication key and every signing seed on every load. -/
private def cached (dir : System.FilePath) (stop : Local.Boundary)
    (inst : V3.Instance p) (slot : V3.Slot p) (number : Fin (keys p.width))
    (build : IO (Xmss.Tree (height p.width))) : IO (Xmss.Tree (height p.width)) := do
  let file := dir / s!"nodes-{slot.val.length}-{number.val}"
  let size := 64 * 2^(height p.width + 1)
  let info := V3.seedInfo (ofArray "bench-nodes-v1".toUTF8) slot (be 4 number.val)
  let key ← openSSL.expand64 inst.prk info
  let data ← try
    IO.FS.withFile file .read fun f => f.read (size + 1).toUSize
  catch _ => pure ByteArray.empty
  if data.size == size then
    let body := data.extract 64 size
    let tag ← openSSL.hmac key.val body
    if let some held := digest? (data.extract 0 64) then
      if (masked held tag).data.foldl (· ||| ·) 0 == 0 then
        if let some tree := decode body (height p.width) 0 then
          stop "cache-hit"
          return tree
  let tree ← build
  let body := nodes tree (ByteArray.mkEmpty size)
  let tag ← openSSL.hmac key.val body
  let pending := dir / "writing"
  try
    if ← pending.pathExists then IO.FS.removeFile pending
    IO.FS.withFile pending .writeNew fun f => do
      f.write tag.val
      f.write body
      f.flush
  catch _ => return tree -- an unavailable cache costs a miss
  -- A test interruption must abort the request, even if stdin closes.
  stop "cache-staged"
  try IO.FS.rename pending file
  catch _ => pure ()
  return tree

/-- Predict the next rollover by asking the unmodified allocator about a
copy with the bottom slot exhausted. No plan is executed on this copy. -/
private def full (width : Nat) : Allocator.Branch → Allocator.Branch
  | .next _ => .next width
  | .active i cert c => .active i cert (full width c)

private abbrev Ahead (p : Profile) := IO.Ref (List (V3.SlotKeys p))

private def prepare (P : Host.HistoryPublisher p) (ahead : Ahead p)
    (trees : Local.Trees p) (stop : Local.Boundary) : IO String := do
  let branch := (← P.shadow.get).state.phase.stored
  unless (Allocator.certificates branch).length + 1 == p.depth do return "inactive"
  let some plan := Allocator.plan (Signer.shape p) (full p.width branch) | return "exhausted"
  let address := plan.address ++ List.replicate plan.remaining.length 0
  let live ← P.session.slots.get
  let mut extra := []
  for level in [plan.address.length - 1:p.depth] do
    let slot ← requireSome (V3.slot? p (address.take level)) "predicted slot"
    unless live.any (·.slot.val == slot.val) do
      extra := (← trees.slot P.session.inst slot) :: extra
      stop "ahead-built"
  ahead.set extra
  return s!"prepared {digits address} {extra.length}"

private def consume (ahead : Ahead p) (trees : Local.Trees p) : Local.Trees p :=
  { trees with slot := fun inst slot => do
      let held ← ahead.get
      if let some keys := held.find? (·.slot.val == slot.val) then
        ahead.set (held.filter (·.slot.val != slot.val))
        return keys
      trees.slot inst slot }

private def publisher (mode : Local.PublisherMode) (p : Profile) (path : System.FilePath)
    (parallel disk : Bool) : IO Unit := do
  unless height p.width == 10 do throw <| IO.userError "height-10 benchmark only"
  let seed ← requireSome (digest? (toArray (← StoreIO.inputBytes))) "expected 64-byte test seed"
  let armed ← IO.mkRef ""
  let stop : Local.Boundary := fun name => do
    if (← armed.get) == name then
      StoreIO.answer s!"paused {name}"
      let _ ← (← IO.getStdin).getLine
      throw <| IO.userError "expected SIGKILL"
  let calls ← IO.mkRef 0
  let tap : Signer.Input → IO Unit := fun x => do
    if x matches .enter then calls.modify (· + 1)
  let jobs := if parallel then Xmss.fourWay (height p.width) else Xmss.serial
  let mut trees := Local.scheduled p jobs
  if disk then
    let dir : System.FilePath := path.toString ++ ".cache"
    if mode matches .create then IO.FS.createDir dir
    let slot := fun (inst : V3.Instance p) (s : V3.Slot p) =>
      inst.slotKeysUsing openSSL jobs (cached dir stop inst s) s
    trees := { slot, root := fun inst =>
      inst.rootFrom openSSL ((·.descriptor) <$> slot inst (V3.rootSlot p)) }
  let ahead ← IO.mkRef []
  Local.withPublisher path mode p seed stop (fun P => do
    StoreIO.answer s!"key {hex P.publicKey}"
    StoreIO.commands fun
      | ["prepare"] => prepare P ahead trees stop
      | ["pause", name] => do armed.set name; return "armed"
      | cmd => StoreIO.publisher P calls cmd) tap (consume ahead trees)

private def testTasks : IO Unit := do
  for failLeft in [true, false] do
    let done ← IO.mkRef false
    let ok : IO Nat := do IO.sleep 10; done.set true; return 4
    let bad : IO Nat := throw (IO.userError "worker failed")
    let pair := if failLeft then Xmss.siblings bad ok else Xmss.siblings ok bad
    unless ((← pair.toBaseIO) matches .error _) && (← done.get) do throw <| IO.userError "lost worker"
  let pair ← Xmss.siblings (do IO.sleep 10; pure 1) (pure 2)
  unless pair == (1, 2) do throw <| IO.userError "swapped children"

def main (args : List String) : IO Unit := do
  if args == ["test-tasks"] then return ← testTasks
  let [jobs, cache, action, path, config] := args | throw <| IO.userError "pause benchmark"
  let (mode, p) ← match action with
    | "create" => do
      let code ← number config
      if h : code < 256 then pure (Local.PublisherMode.create, Profile.ofByte ⟨code, h⟩)
      else throw <| IO.userError "profile"
    | "open" => do
      let key ← bytes config
      let parsed ← requireSome (TrustedKey.decode key) "public key"
      pure (Local.PublisherMode.reopen key, parsed.profile)
    | _ => throw <| IO.userError "expected create or open"
  publisher mode p path (jobs == "4") (cache == "disk")
