/-
Instantiate the authentication reduction with the signer's actual trace.
The profile fixes both allocator and verifier dimensions. The public-key
reader, XMSS verifier and chain checker remain parameters.
-/
import Cylor.TraceSigner

namespace Cylor.Signing

open Allocator Wire

def verifier (p : Profile) (S : Scheme) : Scheme :=
  { S with b := p.width, s := leaves p }

/-- The unqueried-input condition in XmssForgery ranges over all entries
into XMSS for this slot, whether or not the signer released a record. -/
theorem unqueried_iff {p m t P input} :
    (∀ j, (honest p m t).signed P j ≠ some input) ↔
    ∀ e ∈ log p m t, e.call.address.dropLast = P → e.input ≠ input := by
  constructor
  · rintro fresh ⟨⟨a, doc⟩, bytes⟩ mem same eq
    have call : (⟨a, doc⟩ : Call) ∈ calls p t := by
      rw [← log_calls p m t]
      exact List.mem_map_of_mem Entry.call mem
    obtain ⟨Q, j, addr⟩ := split_call call
    change a = Q ++ [j] at addr
    change bytes = input at eq
    subst a bytes
    simp only [List.dropLast_concat] at same
    subst Q
    exact fresh j (signed_iff.mpr ⟨doc, mem⟩)
  · intro fresh j h
    obtain ⟨doc, mem⟩ := signed_iff.mp h
    exact fresh _ mem List.dropLast_concat rfl

/-- Located extraction from the trusted root. The first alternative
identifies a real bottom invocation at the exact address returned by
verification. The second names a forgery among this signature's own records. -/
theorem extract_located (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true) :
    (⟨cs.map (·.i) ++ [msg.i], some ⟨ctx, M⟩⟩ ∈ calls p t ∧
      msg.r = disclosure m (cs.map (·.i)) msg.i ∧ cs.length + 1 = p.depth) ∨
    ForgedIn (verifier p S) (honest p m t) [] cs msg ctx M := by
  rcases Cylor.extract_located (verifier p S) (honest p m t) p.width_le cs [] msg ctx M
      Opened.root accepted with ⟨hr, hc, hM, signed⟩ | forged
  · obtain ⟨call, eq⟩ := (message_iff (p := p) (m := m) (t := t) hr hc hM).mp signed
    exact .inl ⟨call, eq, by simpa using (position call).bottom.mp rfl⟩
  · exact .inr forged

/-- Each certificate of an accepted signature is a logged child invocation
at the path its position opens, with the signer's disclosure and the
signer's descriptor for that child. Otherwise a record of this signature
is a forgery. -/
theorem certified_located (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true) :
    (∀ (before : List (ChildRec (verifier p S))) (c : ChildRec (verifier p S))
        (after : List (ChildRec (verifier p S))), cs = before ++ c :: after →
      ⟨before.map (·.i) ++ [c.i], none⟩ ∈ calls p t ∧
        c.r = disclosure m (before.map (·.i)) c.i ∧
        c.dchild = desc p m (before.map (·.i) ++ [c.i])) ∨
    ForgedIn (verifier p S) (honest p m t) [] cs msg ctx M := by
  rcases Cylor.certified_located (verifier p S) (honest p m t) p.width_le cs [] msg ctx M
      Opened.root accepted with signed | forged
  · left
    intro before c after h
    obtain ⟨hr, hD, s⟩ := signed before c after h
    rw [List.nil_append] at s
    exact (certificate_iff (p := p) (m := m) (t := t) hr hD).mp s
  · exact .inr forged

/-- Extraction with the weaker alternative that some forgery exists. -/
theorem extract (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true) :
    (⟨cs.map (·.i) ++ [msg.i], some ⟨ctx, M⟩⟩ ∈ calls p t ∧
      msg.r = disclosure m (cs.map (·.i)) msg.i ∧ cs.length + 1 = p.depth) ∨
    XmssForgery (verifier p S) (honest p m t) :=
  (extract_located p m t S cs msg ctx M accepted).imp id ForgedIn.forgery

/-- If no record of this signature is a forgery, the verified address is a
real bottom invocation on this context and message. -/
theorem address_located (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true)
    (clean : ¬ ForgedIn (verifier p S) (honest p m t) [] cs msg ctx M) :
    ⟨cs.map (·.i) ++ [msg.i], some ⟨ctx, M⟩⟩ ∈ calls p t :=
  ((extract_located p m t S cs msg ctx M accepted).resolve_right clean).1

/-- Freshness talks only about allocator calls. The forgery is among this
signature's own records. -/
theorem unforgeable_located (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true)
    (fresh : ∀ q ∈ calls p t, q.document ≠ some ⟨ctx, M⟩) :
    ForgedIn (verifier p S) (honest p m t) [] cs msg ctx M := by
  rcases extract_located p m t S cs msg ctx M accepted with ⟨call, _⟩ | forged
  · exact absurd rfl (fresh _ call)
  · exact forged

theorem address_authentic (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true)
    (noForgery : ¬ XmssForgery (verifier p S) (honest p m t)) :
    ⟨cs.map (·.i) ++ [msg.i], some ⟨ctx, M⟩⟩ ∈ calls p t :=
  ((extract p m t S cs msg ctx M accepted).resolve_right noForgery).1

/-- Freshness talks only about allocator calls. -/
theorem unforgeable (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec (verifier p S))) (msg : MsgRec (verifier p S)) (ctx M : Bytes)
    (accepted : verifyFrom (verifier p S) (root p m) (desc p m []) [] cs msg ctx M = true)
    (fresh : ∀ q ∈ calls p t, q.document ≠ some ⟨ctx, M⟩) :
    XmssForgery (verifier p S) (honest p m t) := by
  rcases extract p m t S cs msg ctx M accepted with ⟨call, _⟩ | forged
  · exact absurd rfl (fresh _ call)
  · exact forged

end Cylor.Signing
