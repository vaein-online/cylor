/-
Digest failures in history revision 2. Carry the relation on providers
through the two inspections, the bridge walk and the reader's rules.
All comparisons use the same pin, and deliveries and restarts use the
same configuration and stored data.
-/
import Cylor.Receive
import Cylor.Failure

namespace Cylor

open Crypto

namespace History

open Wire
open Reader (Record Endpoint)

section Related

variable {m n : Type → Type} [Monad m] [Monad n] (R : Related m n)
  {h : Hashes m} {k : Hashes n} (same : R.Providers h k)
include same

theorem pin_related (publicKey app : Bytes) :
    R.rel (pin h publicKey app) (pin k publicKey app) := by
  unfold pin
  split
  · exact R.pure _
  · exact R.bind (same.sha3_512 _) fun _ => R.pure _

variable (p : Pin)

theorem Pin.domain_related : RelatedDomains R (p.domain h) (p.domain k) :=
  ⟨rfl, rfl, fun _ => R.bind (same.sha3_512 _) fun _ => R.pure _⟩

theorem Pin.verifier_related (x doc : Bytes) (sig : Signature) :
    R.rel ((p.verifier h).verify x doc sig) ((p.verifier k).verify x doc sig) := by
  unfold Pin.verifier
  refine R.bind (V3.verify_related R same _ _ _ _) fun _ => ?_
  split <;> exact R.pure _

theorem initialHead_related :
    R.rel (initialHead (p.domain h)) (initialHead (p.domain k)) :=
  R.bind ((Pin.domain_related R same p).hash _) fun _ => R.pure _

variable [LawfulMonad m] [LawfulMonad n]

theorem endpoint_related (r : Record) :
    R.rel (endpoint (p.verifier h) r) (endpoint (p.verifier k) r) := by
  have hash := (Pin.domain_related R same p).hash
  simp only [endpoint, Pin.verifier, Pin.domain, context, pure_bind]
  split <;> try exact R.pure _
  split <;> try exact R.pure _
  refine R.bind (Pin.verifier_related R same p _ _ _) fun _ => ?_
  split
  · exact R.bind (hash _) fun _ => R.bind (hash _) fun _ => R.pure _
  · exact R.pure _

theorem inspect_related (r : Record) :
    R.rel (inspect (p.verifier h) r) (inspect (p.verifier k) r) := by
  have hash := (Pin.domain_related R same p).hash
  simp only [inspect, Pin.verifier, Pin.domain, context, pure_bind]
  split <;> try exact R.pure _
  split <;> try exact R.pure _
  refine R.bind (Pin.verifier_related R same p _ _ _) fun _ => ?_
  split <;> try exact R.pure _
  -- Only index zero checks the genesis commitment.
  split
  · refine R.bind (initialHead_related R same p) fun _ => ?_
    split <;> try exact R.pure _
    split
    · exact R.pure _
    · exact R.bind (hash _) fun _ => R.bind (hash _) fun _ => R.pure _
  · split
    · exact R.pure _
    · exact R.bind (hash _) fun _ => R.bind (hash _) fun _ => R.pure _

theorem compareEndpoints_related (a b : Endpoint) (bridge : Option ByteArray) :
    R.rel (compareEndpoints p.key.profile (p.domain h) a b bridge)
      (compareEndpoints p.key.profile (p.domain k) a b bridge) := by
  have link := link_related R (Pin.domain_related R same p) p.key.profile
  unfold compareEndpoints
  split
  · exact R.map _ (link _ _ _ _)
  split
  · exact R.map _ (link _ _ _ _)
  · exact R.pure _

theorem compare_related (left right : Record) (bridge : Option ByteArray) :
    R.rel (compare (p.verifier h) left right bridge)
      (compare (p.verifier k) left right bridge) := by
  unfold compare
  refine R.bind (inspect_related R same p left) fun _ => ?_
  split
  · refine R.bind (inspect_related R same p right) fun _ => ?_
    split
    · exact compareEndpoints_related R same p _ _ _
    · exact R.pure _
  · exact R.pure _

end Related
end History

namespace Reader

section Related

variable {m n : Type → Type} [Monad m] [Monad n] (R : Related m n)

/-- The reader makes only these two local checks. -/
structure RelatedChecks (a : Checks m) (b : Checks n) : Prop where
  endpoint : ∀ r, R.rel (a.endpoint r) (b.endpoint r)
  bridge : ∀ h e input, R.rel (a.bridge h e input) (b.bridge h e input)

variable {a : Checks m} {b : Checks n} (same : RelatedChecks R a b) (cfg : Config)
include same

theorem inspectM_related (r : Record) :
    R.rel (inspectM cfg a r) (inspectM cfg b r) := by
  unfold inspectM
  refine R.bind (same.endpoint r) fun _ => ?_
  split
  · exact R.pure _
  split
  · exact R.pure _
  split <;> exact R.pure _

theorem forwardM_related (c : Checkpoint) (e : Entry) (bridge : Option ByteArray) :
    R.rel (forwardM cfg a c e bridge) (forwardM cfg b c e bridge) := by
  dsimp only [forwardM]
  split
  · exact R.pure _
  split
  · exact R.pure _
  split
  · split
    · exact R.pure _
    split <;> exact R.pure _
  split
  · exact R.pure _
  · refine R.bind (same.bridge _ _ _) fun _ => ?_
    split <;> exact R.pure _

theorem proposeM_related (c : Checkpoint) (e : Entry) (d : Delivery) :
    R.rel (proposeM cfg a c e d) (proposeM cfg b c e d) := by
  unfold proposeM
  split
  · split <;> exact R.pure _
  split
  · exact R.pure _
  · exact forwardM_related R same cfg _ _ _

theorem assessM_related (c : Checkpoint) (r : Record) (d : Delivery) :
    R.rel (assessM cfg a c r d) (assessM cfg b c r d) := by
  unfold assessM
  refine R.bind (inspectM_related R same cfg r) fun _ => ?_
  split
  · exact R.pure _
  · exact R.bind (proposeM_related R same cfg c _ d) fun _ => R.pure _

theorem receiveM_related (c : Checkpoint) (r : Record) (d : Delivery) :
    R.rel (receiveM cfg a c r d) (receiveM cfg b c r d) :=
  R.bind (assessM_related R same cfg c r d) fun _ => R.pure _

theorem restoreM_related (records : List Record) (done : List Entry) :
    R.rel (restoreM cfg a records done) (restoreM cfg b records done) := by
  induction records generalizing done with
  | nil => exact R.pure _
  | cons r rest ih =>
    simp only [restoreM]
    refine R.bind (inspectM_related R same cfg r) fun _ => ?_
    split
    · exact R.pure _
    · exact ih _

theorem reopenM_related (stored : Stored) :
    R.rel (reopenM cfg a stored) (reopenM cfg b stored) := by
  unfold reopenM
  split
  · exact R.pure _
  · exact R.bind (R.pure _) fun _ =>
      R.bind (restoreM_related R same cfg stored.records []) fun _ => R.pure _

end Related
end Reader

namespace History

open Reader (Record)

theorem checks_related {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (R : Related m n) {h : Hashes m} {k : Hashes n} (same : R.Providers h k) (p : Pin) :
    Reader.RelatedChecks R (checks (p.verifier h)) (checks (p.verifier k)) where
  endpoint := endpoint_related R same p
  bridge _ e _ := R.map (classify e) (scan_related R (Pin.domain_related R same p) _ _ _ _)

/-! ## Comparison -/

/-- The result includes the exact bridge bytes to retain on conflict.
The two records in `evidence` are the fixed inputs. -/
theorem compare_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (p : Pin) (left right : Record) (bridge : Option ByteArray) :
    compare (p.verifier flaky) left right bridge = none ∨
      compare (p.verifier flaky) left right bridge =
        some (compare (p.verifier hashes) left right bridge) :=
  compare_related failing (failing_providers same) p left right bridge

theorem compare_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (p : Pin) (left right : Record)
    (bridge : Option ByteArray) (s : σ) :
    (∃ e s', compare (p.verifier provider) left right bridge s = .error e s') ∨
      ∃ s', compare (p.verifier provider) left right bridge s =
        .ok (compare (p.verifier hashes) left right bridge) s' :=
  compare_related (throwing ε σ) (throwing_providers same) p left right bridge s

theorem compare_failAt (hashes : Hashes Id) (n : Nat) (p : Pin) (left right : Record)
    (bridge : Option ByteArray) :
    (compare (p.verifier (failAt n hashes)) left right bridge).run 0 =
      if n < calls (compare (p.verifier (counted hashes)) left right bridge) then none
      else some (compare (p.verifier hashes) left right bridge,
        calls (compare (p.verifier (counted hashes)) left right bridge)) :=
  cut_run (compare_related (cutAt n) (cutAt_providers n hashes) p left right bridge)
    (compare_related counting (counting_providers hashes) p left right bridge)

end History

namespace Reader

open History (Pin checks checks_related)

/-! ## Delivery -/

/-- The whole pair agrees, including coverage, retained records and any
conflict evidence. Failure gives neither a checkpoint nor a decision. -/
theorem receiveM_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (p : Pin) (cfg : Config) (c : Checkpoint)
    (r : Record) (d : Delivery) :
    receiveM cfg (checks (p.verifier flaky)) c r d = none ∨
      receiveM cfg (checks (p.verifier flaky)) c r d =
        some (receiveM cfg (checks (p.verifier hashes)) c r d) :=
  receiveM_related failing (checks_related failing (failing_providers same) p) cfg c r d

theorem receiveM_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (p : Pin) (cfg : Config) (c : Checkpoint)
    (r : Record) (d : Delivery) (s : σ) :
    (∃ e s', receiveM cfg (checks (p.verifier provider)) c r d s = .error e s') ∨
      ∃ s', receiveM cfg (checks (p.verifier provider)) c r d s =
        .ok (receiveM cfg (checks (p.verifier hashes)) c r d) s' :=
  receiveM_related (throwing ε σ)
    (checks_related _ (throwing_providers same) p) cfg c r d s

theorem receiveM_failAt (hashes : Hashes Id) (n : Nat) (p : Pin) (cfg : Config)
    (c : Checkpoint) (r : Record) (d : Delivery) :
    (receiveM cfg (checks (p.verifier (failAt n hashes))) c r d).run 0 =
      if n < calls (receiveM cfg (checks (p.verifier (counted hashes))) c r d) then none
      else some (receiveM cfg (checks (p.verifier hashes)) c r d,
        calls (receiveM cfg (checks (p.verifier (counted hashes))) c r d)) :=
  cut_run (receiveM_related (cutAt n) (checks_related _ (cutAt_providers n hashes) p) cfg c r d)
    (receiveM_related counting (checks_related _ (counting_providers hashes) p) cfg c r d)

/-! ## Restart -/

/-- The outer `none` means failure. A completed restart that refuses
the image returns `some none`. No partial archive comes back. -/
theorem reopenM_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (p : Pin) (cfg : Config) (stored : Stored) :
    reopenM cfg (checks (p.verifier flaky)) stored = none ∨
      reopenM cfg (checks (p.verifier flaky)) stored =
        some (reopenM cfg (checks (p.verifier hashes)) stored) :=
  reopenM_related failing (checks_related failing (failing_providers same) p) cfg stored

theorem reopenM_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (p : Pin) (cfg : Config) (stored : Stored) (s : σ) :
    (∃ e s', reopenM cfg (checks (p.verifier provider)) stored s = .error e s') ∨
      ∃ s', reopenM cfg (checks (p.verifier provider)) stored s =
        .ok (reopenM cfg (checks (p.verifier hashes)) stored) s' :=
  reopenM_related (throwing ε σ)
    (checks_related _ (throwing_providers same) p) cfg stored s

theorem reopenM_failAt (hashes : Hashes Id) (n : Nat) (p : Pin) (cfg : Config) (stored : Stored) :
    (reopenM cfg (checks (p.verifier (failAt n hashes))) stored).run 0 =
      if n < calls (reopenM cfg (checks (p.verifier (counted hashes))) stored) then none
      else some (reopenM cfg (checks (p.verifier hashes)) stored,
        calls (reopenM cfg (checks (p.verifier (counted hashes))) stored)) :=
  cut_run (reopenM_related (cutAt n) (checks_related _ (cutAt_providers n hashes) p) cfg stored)
    (reopenM_related counting (checks_related _ (counting_providers hashes) p) cfg stored)

end Reader
end Cylor
