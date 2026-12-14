/-
One request of the revision 2 publisher. Each node names the one effect
to perform and what to do with its answer. Only the driver needs IO.
-/
import Cylor.Admission
import Cylor.Replies
import Cylor.Signer

namespace Cylor.Publisher

open Allocator (Request)
open Host

/-- The signer machine immediately before release names the reservation. -/
def releaseAddress (M : Signer.Machine) : Option (List Nat) :=
  match M.state.phase with
  | .reserved plan _ => some plan.address
  | _ => none

inductive Program (α : Type) where
  | done (reply : α)
  | view (app : Bytes) (k : Nat) (next : View → Program α)
  | admit (app : Bytes) (k : Nat) (doc : Bytes) (rows : View) (next : Admission → Program α)
  | sign (request : Request) (next : Reply → Option (List Nat) → Program α)
  | verify (request : Request) (signature : Bytes) (next : Option (List Nat) → Program α)
  | row (app : Bytes) (k : Nat) (before doc : Bytes) (address : List Nat) (signature : Bytes)
      (next : Row → Program α)
  | append (app : Bytes) (row : Row) (next : Ack → Program α)

namespace Program

def filed (row : Row) : Ack → Program Published
  | .acknowledged => .done (.package row.package)
  | .uncertain => .done .storageError
  | .fenced => .done .lostOwnership

def signed (app : Bytes) (k : Nat) (before : Bytes) (r : Request) :
    Reply → Option (List Nat) → Program Published
  | .signature sig, some address =>
    .verify r sig fun verified =>
      if verified = some address then
        .row app k before r.message address sig fun row => .append app row (filed row)
      else .done (.failed "signature does not verify at its reserved address")
  | .signature _, none => .done (.failed "no reserved address")
  | .exhausted, _ => .done .exhausted
  | .refused, _ => .done .refused
  | .storageError, _ => .done .storageError
  | .lostOwnership, _ => .done .lostOwnership
  | .closed, _ => .done .closed
  | .failed reason, _ => .done (.failed reason)

def publish (app : Bytes) (k : Nat) (doc : Bytes) : Program Published :=
  .view app k fun rows => .admit app k doc rows fun
    | .published package => .done (.package package)
    | .conflict => .done .conflict
    | .refused => .done .refused
    | .sign before r => .sign r (signed app k before r)

def plain (r : Request) : Program Reply :=
  if admitPlain r then .sign r fun reply _ => .done reply else .done .refused

def recover (app : Bytes) (k : Nat) : Program Recovered :=
  .view app k fun rows =>
    match rows.found with
    | some saved => .done (Recovered.row saved.package saved.skip)
    | none => .done .missing

end Program
end Cylor.Publisher
