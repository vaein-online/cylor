/-
History revision 2, publication on real bytes. The native publisher asks
the v3 signer for one signature and files one row. What it decides before
that call and what it files after it are written here in a monad, so that
they can hash through a fallible provider.
Result: for deterministic hashes they are the branches of `Publisher.step`.
-/
import Cylor.Publication
import Cylor.Crypto

namespace Cylor.Publisher

open Allocator History

variable {m : Type → Type} [Monad m]

/-- What a request needs from its application's rows: how many there are,
the row at the requested index and the newest row. -/
structure View where
  count : Nat
  found : Option Row
  last : Option Row

def View.of (rows : List Row) (k : Nat) : View := ⟨rows.length, rows[k]?, rows.getLast?⟩

/-- The decision on a publish request, before any position is touched. -/
inductive Admission where
  /-- A retry of a committed record. The stored package is the answer. -/
  | published (package : Bytes)
  /-- The index is committed to another document. -/
  | conflict
  | refused
  /-- The next record. Sign this document under this context, which names
  `before` as the current commitment of the application. -/
  | sign (before : Bytes) (request : Request)

/-- `C[0]`. -/
def genesisM (d : DomainM m) : m Bytes := d.hash (F initLabel [d.root, d.app])

def headM (d : DomainM m) : Option Row → m Bytes
  | some r => pure r.commitment
  | none => genesisM d

/-- `E[k]` for a document under the context of index `k` after `before`. -/
def digestM (d : DomainM m) (k : Nat) (before doc : Bytes) : m Bytes :=
  d.hash (documentInput d (context d k before) doc)

/-- Look for a committed row first. Only the next free index of an
application, within the profile's capacity, reaches the signer. -/
def admitM (p : Wire.Profile) (d : DomainM m) (view : View) (k : Nat) (doc : Bytes) :
    m Admission :=
  match view.found with
  | some r => do
    if Fits doc then
      return if (← digestM d k r.before doc) = r.digest then .published r.package else .conflict
    else return .conflict
  | none => do
    let c ← headM d view.last
    if k = view.count ∧ k < p.capacity ∧ Fits d.app ∧ Fits (context d k c) ∧ Fits doc then
      return .sign c ⟨context d k c, doc⟩
    else return .refused

/-- The row for a signature at `address`: `E[k]`, then `C[k+1]`. -/
def rowM (d : DomainM m) (k : Nat) (before doc : Bytes) (address : List Nat) (sig : Bytes) :
    m Row := do
  let e ← digestM d k before doc
  return ⟨k, before, sig, address, e, ← d.hash (stepInput d k before ⟨pathEnc address, e⟩)⟩

/-- A plain request passes when its context lies outside both history
namespaces and both of its fields can be framed. -/
def admitPlain (r : Request) : Bool :=
  !reserved r.context && decide (Fits r.context ∧ Fits r.message)

/-! The publisher uses the same root and application under both providers. -/

section Related

open Crypto Wire

def domainM (hashes : Hashes m) (root app : Bytes) : DomainM m :=
  ⟨root, app, fun x => do return ofArray (← hashes.sha3_512 (toArray x)).val⟩

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {h' : Hashes n}
  (same : R.Providers h h') (root app : Bytes)
include same

private theorem hash_related (x : Bytes) :
    R.rel ((domainM h root app).hash x) ((domainM h' root app).hash x) :=
  R.bind (same.sha3_512 _) fun _ => R.pure _

theorem genesisM_related :
    R.rel (genesisM (domainM h root app)) (genesisM (domainM h' root app)) :=
  hash_related R same root app _

theorem headM_related (last : Option Row) :
    R.rel (headM (domainM h root app) last) (headM (domainM h' root app) last) := by
  cases last with
  | none => exact genesisM_related R same root app
  | some _ => exact R.pure _

theorem digestM_related (k : Nat) (before doc : Bytes) :
    R.rel (digestM (domainM h root app) k before doc)
      (digestM (domainM h' root app) k before doc) :=
  hash_related R same root app _

theorem admitM_related (p : Profile) (view : View) (k : Nat) (doc : Bytes) :
    R.rel (admitM p (domainM h root app) view k doc)
      (admitM p (domainM h' root app) view k doc) := by
  unfold admitM
  split
  · split
    · exact R.bind (digestM_related R same root app _ _ _) fun _ => R.pure _
    · exact R.pure _
  · refine R.bind (headM_related R same root app _) fun _ => ?_
    simp only [domainM, context]
    split <;> exact R.pure _

theorem rowM_related (k : Nat) (before doc : Bytes) (address : List Nat) (sig : Bytes) :
    R.rel (rowM (domainM h root app) k before doc address sig)
      (rowM (domainM h' root app) k before doc address sig) :=
  R.bind (digestM_related R same root app k before doc) fun _ =>
    R.bind (hash_related R same root app _) fun _ => R.pure _

end Related

/-! For deterministic hashes these are the publisher's own branches. -/

theorem headM_eq (d : Domain) (rows : List Row) : headM d rows.getLast? = head d rows := by
  unfold head
  cases rows.getLast? <;> rfl

/-- **A publish request.** The decision made on real bytes is the branch
that `Publisher.step` takes: the stored package, a conflict, a refusal, or
a reservation for this job. -/
theorem submit_publish (cfg : Config) (book : Archive) (c : Branch) (app : Bytes) (k : Nat)
    (doc : Bytes) (w : Write) :
    step cfg ⟨book, .ready c⟩ (.submit (.publish app k doc) w) =
      match admitM cfg.profile (cfg.domain app) (View.of (book app) k) k doc with
      | .published package => (⟨book, .ready c⟩, .published app k package)
      | .conflict => (⟨book, .ready c⟩, .conflict)
      | .refused => (⟨book, .ready c⟩, .refused)
      | .sign _ _ => reserve cfg book c (.publish app k doc) w := by
  simp only [step, submit, admitM, View.of, headM_eq, digestM, digest, bind, pure]
  cases (book app)[k]? with
  | some r =>
    by_cases fits : Fits doc
    · by_cases same : (cfg.domain app).hash
          (documentInput (cfg.domain app) (context (cfg.domain app) k r.before) doc) = r.digest
      · simp [fits, same]
      · simp [fits, same]
    · simp [fits]
  | none =>
    by_cases next : k = (book app).length ∧ k < cfg.profile.capacity ∧ Fits app ∧
        Fits (context (cfg.domain app) k (head (cfg.domain app) (book app))) ∧ Fits doc
    · have same : k = (book app).length ∧ k < cfg.profile.capacity ∧ Fits (cfg.domain app).app ∧
          Fits (context (cfg.domain app) k (head (cfg.domain app) (book app))) ∧ Fits doc := next
      rw [if_pos next, if_pos same]
    · have same : ¬(k = (book app).length ∧ k < cfg.profile.capacity ∧
          Fits (cfg.domain app).app ∧
          Fits (context (cfg.domain app) k (head (cfg.domain app) (book app))) ∧ Fits doc) := next
      rw [if_neg next, if_neg same]

/-- The context handed to the signer names the next index and the current
commitment of the application. It is the request of the publisher's job. -/
theorem admitted_request {cfg : Config} {book : Archive} {app : Bytes} {k : Nat} {doc : Bytes}
    {before : Bytes} {request : Request}
    (h : admitM cfg.profile (cfg.domain app) (View.of (book app) k) k doc =
      .sign before request) :
    k = (book app).length ∧ before = head (cfg.domain app) (book app) ∧
      request = Job.request cfg book (.publish app k doc) := by
  simp only [admitM, View.of, headM_eq, digestM, bind, pure] at h
  split at h
  · split at h
    · split at h <;> contradiction
    · contradiction
  · split at h
    · rename_i next
      cases h
      exact ⟨next.1, rfl, rfl⟩
    · contradiction

/-- **A plain request.** -/
theorem submit_plain (cfg : Config) (book : Archive) (c : Branch) (r : Request) (w : Write) :
    step cfg ⟨book, .ready c⟩ (.submit (.plain r) w) =
      if admitPlain r then reserve cfg book c (.plain r) w
      else (⟨book, .ready c⟩, .refused) := by
  simp only [step, submit, admitPlain]
  by_cases blocked : reserved r.context = true <;>
    by_cases fits : Fits r.context ∧ Fits r.message <;> simp [blocked, fits]

/-- **The filed row** is the row that the publisher commits for a signature
at this address. -/
theorem rowM_eq (d : Domain) (rows : List Row) (doc : Bytes) (address : List Nat) (sig : Bytes) :
    rowM d rows.length (head d rows) doc address sig = makeRow d rows doc address sig := rfl

end Cylor.Publisher
