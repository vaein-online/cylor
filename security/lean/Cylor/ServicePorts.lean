/-
Pure decisions at the signing service's ports. The live payload in the
executable includes the open database session and the signer. None of it
survives a stop. The database supplies current, pinned rows or fails.
-/
import Cylor.Backend

namespace Cylor.Service

open Backend (Owner ReaderKey Evidence Checkpoint Change)

inductive Status (α : Type) where
  | stopped
  | live (session : α)
  | retired

inductive Denied where
  | retired | stopped | refused | busy
  deriving DecidableEq, Repr

/-- The gate is taken once, before the token check. Losing the gate
never gives the caller a session, even when it knows the owner. -/
def admit (free : Bool) (mode : Status α) (owner : α → Owner) (actor : Owner) :
    Except Denied α :=
  if !free then .error .busy
  else match mode with
    | .retired => .error .retired
    | .stopped => .error .stopped
    | .live l => if actor = owner l then .ok l else .error .refused

/-- Recovery is the only way out of a stop on an existing root. -/
def recovery (mode : Status α) (facts : Evidence) : Except Denied Unit :=
  match mode with
  | .retired => .error .retired
  | .live _ => .error .refused
  | .stopped =>
    if facts.signerFenced && facts.primaryExclusive && facts.identityMatches && facts.latest
    then .ok () else .error .stopped

/-- The owner to install and return from the locked root row. -/
def successor (old : Owner) (principal : Nat) : Owner :=
  ⟨principal, old.generation + 1⟩

def Status.halt : Status α → Status α
  | .retired => .retired
  | _ => .stopped

/-- An unconfirmed directory write leaves this process closed. Reopening
the directory determines which image survived. -/
def Status.afterRetire (mode : Status α) (confirmed : Bool) : Status α :=
  if confirmed then .retired else mode.halt

def onOpen (hasSeed : Bool) : Status α := if hasSeed then .stopped else .retired

/-- The reader row is looked up by root and reader id. Check every pin
against the row before using the cached checkpoint or saving a change. -/
def pinned (requested stored : ReaderKey) : Bool := decide (requested = stored)

/-- The verifier supplies the change. The locked row supplies the current
version. Only a matching version permits use of the held checkpoint. -/
inductive Save where
  | staleVersion
  | refused
  | write (next : Checkpoint)

def planSave (p : Wire.Profile) (archive : Bool) (version : Nat)
    (c : Checkpoint) (change : Change) : Save :=
  if version ≠ c.version then .staleVersion
  else
    -- update reads only the profile and retention. No digest is called.
    let zero : Signing.Fixed 64 := ⟨List.replicate 64 0, List.length_replicate ..⟩
    let cfg : Backend.Config := ⟨⟨p, zero, fun _ => zero⟩, 0, [], archive⟩
    match Backend.update cfg c change with
    | none => .refused
    | some next => .write next

end Cylor.Service
