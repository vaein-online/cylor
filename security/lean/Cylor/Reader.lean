/-
History revision 2. The verifier and bridge checker run locally under one
fixed key and application. Neither endpoints nor verification outcomes are
read from peers. The only mutable input to receive is a checkpoint.
-/
import Cylor.Wire

namespace Cylor.Reader

structure Scope where
  key : Bytes
  app : Bytes
  archive : Bool
  deriving DecidableEq

/-- Keep payloads packed between requests. The verifier reads one
record at a time as the original byte lists. -/
structure Payload where
  data : ByteArray

/-- Compare in place. A search for earlier evidence can compare the
same long document with thousands of shorter ones. -/
def Payload.same (a b : Payload) : Bool :=
  if h : a.data.size = b.data.size then
    a.data.size.all fun i hi => a.data[i] == b.data[i]'(h ▸ hi)
  else false

private theorem all_at {n : Nat} {f : (i : Nat) → i < n → Bool} (ok : n.all f = true)
    (i : Nat) (hi : i < n) : f i hi = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.all_succ, Bool.and_eq_true] at ok
    by_cases last : i = n
    · subst i; exact ok.2
    · exact ih ok.1 (by omega)

theorem Payload.same_iff (a b : Payload) : a.same b = true ↔ a = b := by
  unfold same
  split
  · rename_i h
    constructor
    · intro test
      have eq : a.data.data = b.data.data := by
        apply Array.ext _ _ h
        intro i ha hb
        exact eq_of_beq (all_at test i ha)
      rcases a with ⟨⟨_⟩⟩
      rcases b with ⟨⟨_⟩⟩
      simpa using eq
    · rintro rfl
      simp [Nat.all_eq_finRange_all]
  · rename_i h
    exact iff_of_false (by decide) (fun eq => h (eq ▸ rfl))

instance : DecidableEq Payload := fun a b =>
  withPtrEqDecEq a b fun _ => decidable_of_iff _ (a.same_iff b)

instance : Repr Payload where
  reprPrec p := reprPrec (Wire.ofArray p.data)

def pack (xs : Bytes) : Payload := ⟨Wire.toArray xs⟩
def Payload.bytes (p : Payload) : Bytes := Wire.ofArray p.data

@[simp] theorem unpack_pack (xs : Bytes) : (pack xs).bytes = xs := Wire.array_roundtrip xs

@[simp] theorem pack_unpack (p : Payload) : pack p.bytes = p := by
  simp [pack, Payload.bytes, Wire.bytes_roundtrip]

theorem pack_size (xs : Bytes) : (pack xs).data.size = xs.length := by
  simp [pack, Wire.toArray, ByteArray.size]

structure Record where
  packedDocument : Payload
  packedPackage : Payload
  deriving DecidableEq, Repr

def Record.ofBytes (document package : Bytes) : Record := ⟨pack document, pack package⟩
def Record.document (r : Record) := r.packedDocument.bytes
def Record.package (r : Record) := r.packedPackage.bytes

theorem Record.roundtrip (r : Record) : Record.ofBytes r.document r.package = r := by
  simp [ofBytes, document, package]

/-- Store the successor of the physical ordinal. Zero denotes genesis. -/
structure Head where
  count : Nat
  commitment : Bytes
  nextOrdinal : Nat
  deriving DecidableEq

structure Endpoint where
  k : Nat
  before : Bytes
  commitment : Bytes
  ordinal : Nat

def Endpoint.after (e : Endpoint) : Head := ⟨e.k + 1, e.commitment, e.ordinal + 1⟩

structure Entry where
  record : Record
  endpoint : Endpoint

inductive BridgeCheck where
  | malformed
  | mismatch
  | unordered  -- reproduced the signed commitment
  | verified

structure Config where
  scope : Scope
  genesis : Bytes
  verify : Record → Option Endpoint
  checkBridge : Head → Endpoint → Bytes → BridgeCheck

structure Options where
  bridge : Option Bytes := none
  adopt : Bool := false
  requireFull : Bool := false

inductive Rejection where
  | invalid | impossible | authentic | gap | badBridge | incomplete
  | old | stale | adoptionError
  deriving DecidableEq

def inspect (cfg : Config) (record : Record) : Except Rejection Entry :=
  match cfg.verify record with
  | none => .error .invalid
  | some e =>
    if e.k = 0 ∧ e.before ≠ cfg.genesis then .error .invalid
    else if e.k > e.ordinal then .error .impossible
    else .ok ⟨record, e⟩

structure Coverage where
  adoptedAt : Option Nat := none
  skipped : List (Nat × Nat) := []

/-- Newest first. Compact mode keeps at most one signed record. -/
structure Checkpoint extends Coverage where
  kept : List Entry := []

def initial : Checkpoint := {}

def head (cfg : Config) (c : Checkpoint) : Head :=
  match c.kept with
  | [] => ⟨0, cfg.genesis, 0⟩
  | e :: _ => e.endpoint.after

def verifiedPrefix (cfg : Config) (c : Checkpoint) : Nat :=
  if c.adoptedAt.isSome then 0
  else match c.skipped with
    | [] => (head cfg c).count
    | (start, _) :: _ => start

def complete (cfg : Config) (c : Checkpoint) : Bool :=
  verifiedPrefix cfg c == (head cfg c).count

/-- Only signed records and coverage survive restart. Conflict evidence
can be appended independently. The store must return the latest intact
snapshot for this revision and scope. -/
structure Stored extends Coverage where
  scope : Scope
  records : List Record

def save (cfg : Config) (c : Checkpoint) : Stored :=
  ⟨c.toCoverage, cfg.scope, c.kept.map Entry.record⟩

def reopen (cfg : Config) (s : Stored) : Option Checkpoint := do
  guard (s.scope = cfg.scope)
  let kept ← s.records.mapM (fun r => (inspect cfg r).toOption)
  return ⟨s.toCoverage, kept⟩

structure Evidence where
  first : Record
  second : Record
  bridge : Option Bytes

inductive Advance where
  | linked | bridged | adopted
  deriving DecidableEq

inductive Decision where
  | accept (kind : Advance) (entry : Entry)
  | reject (reason : Rejection)
  | conflict (evidence : Evidence)

/-- A contradiction at genesis has only one signed endpoint. -/
def contradiction (c : Checkpoint) (e : Entry) (proof : Option Bytes) : Decision :=
  match c.kept with
  | [] => .reject .impossible
  | past :: _ => .conflict ⟨past.record, e.record, proof⟩

def retained (c : Checkpoint) (k : Nat) :=
  c.kept.find? fun old => old.endpoint.k == k

def compareOld (c : Checkpoint) (e : Entry) : Decision :=
  match retained c e.endpoint.k with
  | none => .reject .old
  | some prior =>
    if prior.endpoint.after = e.endpoint.after then .reject .stale
    else .conflict ⟨prior.record, e.record, none⟩

/-- Test signed endpoints before consulting any untrusted bridge. A
present empty bridge and an absent bridge differ for a positive gap. -/
def forward (cfg : Config) (c : Checkpoint) (e : Entry) (bridge : Option Bytes) : Decision :=
  let h := head cfg c
  let x := e.endpoint
  if h.count = 0 ∧ x.k > 0 ∧ bridge = none then .reject .authentic
  else if x.ordinal < h.nextOrdinal + (x.k - h.count) then contradiction c e none
  else if x.k = h.count then
    if x.before ≠ h.commitment then contradiction c e none
    else if bridge.getD [] = [] then .accept .linked e
    else .reject .badBridge
  else match bridge with
    | none => .reject .gap
    | some bytes =>
      match cfg.checkBridge h x bytes with
      | .malformed => .reject .badBridge
      | .mismatch => .reject .gap
      | .unordered => contradiction c e (some bytes)
      | .verified => .accept .bridged e

def propose (cfg : Config) (c : Checkpoint) (e : Entry) (opts : Options) : Decision :=
  if opts.adopt then
    if (head cfg c).count = 0 ∧ e.endpoint.k > 0 ∧ opts.bridge = none then .accept .adopted e
    else .reject .adoptionError
  else if e.endpoint.k < (head cfg c).count then compareOld c e
  else forward cfg c e opts.bridge

def requireFull (cfg : Config) (c : Checkpoint) (opts : Options) : Decision → Decision
  | .accept kind e =>
    if opts.requireFull ∧ (kind ≠ .linked ∨ complete cfg c = false) then .reject .incomplete
    else .accept kind e
  | other => other

def assess (cfg : Config) (c : Checkpoint) (r : Record) (opts : Options) : Decision :=
  match inspect cfg r with
  | .error reason => .reject reason
  | .ok e => requireFull cfg c opts (propose cfg c e opts)

def advance (cfg : Config) (c : Checkpoint) (kind : Advance) (e : Entry) : Checkpoint :=
  let kept := e :: (if cfg.scope.archive then c.kept else [])
  match kind with
  | .linked => { c with kept }
  | .adopted => { c with kept, adoptedAt := some e.endpoint.k }
  | .bridged => { c with kept, skipped := c.skipped ++ [((head cfg c).count, e.endpoint.k)] }

def update (cfg : Config) (c : Checkpoint) : Decision → Checkpoint
  | .accept kind e => advance cfg c kind e
  | _ => c

def receive (cfg : Config) (c : Checkpoint) (r : Record) (opts : Options := {}) :=
  let out := assess cfg c r opts
  (update cfg c out, out)

end Cylor.Reader
