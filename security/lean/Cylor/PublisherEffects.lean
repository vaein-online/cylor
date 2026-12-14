/-
Runs of the pure publisher program. The ledger exposes the current view
and tells the owner only whether an append was acknowledged. The trace
also records what actually landed, for comparison after recovery.
-/
import Cylor.PublisherSigning

namespace Cylor.Publisher

open Allocator (Branch Plan Request)
open Host

inductive Outcome where
  | acknowledged
  | uncertain (landed : Bool)
  | fenced

def Outcome.ack : Outcome → Ack
  | .acknowledged => .acknowledged
  | .uncertain _ => .uncertain
  | .fenced => .fenced

def Outcome.store (book : Archive) (app : Bytes) (row : Row) : Outcome → Archive
  | .acknowledged | .uncertain true => insert book app row
  | .uncertain false | .fenced => book

inductive Effect where
  | view (app : Bytes) (k : Nat) (rows : View)
  | sign (request : Request) (rest : List Signer.Input) (reply : Reply) (addr : Option (List Nat))
  | verify (request : Request) (sig : Bytes) (result : Option (List Nat))
  | append (app : Bytes) (row : Row) (outcome : Outcome)

def inputs (es : List Effect) : List Signer.Input :=
  es.flatMap fun
    | .sign r xs .. => .sign r :: xs
    | _ => []

def stored (book : Archive) (es : List Effect) : Archive :=
  es.foldl (fun rows e => match e with
    | .append app row w => w.store rows app row
    | _ => rows) book

/-- Interpret the very same nodes as the IO driver. The check can be
any verifier, including V3.verify under a fixed key. No assumption says
that a released signature will pass. -/
abbrev Check := Request → Bytes → Option (List Nat)

inductive Exec (cfg : Config) (check : Check) {α : Type} :
    Program α → Archive → Signer.Machine → List Effect → α → Prop where
  | done : Exec cfg check (.done reply) book M [] reply
  | view (tail : Exec cfg check (next (View.of (book app) k)) book M es reply) :
      Exec cfg check (.view app k next) book M (.view app k (View.of (book app) k) :: es) reply
  | admit (tail : Exec cfg check
        (next (admitM cfg.profile (cfg.domain app) rows k doc)) book M es reply) :
      Exec cfg check (.admit app k doc rows next) book M es reply
  | sign (session : SessionRun cfg.profile M r xs result addr)
      (tail : Exec cfg check (next result addr) book
        (Signer.run cfg.profile M (.sign r :: xs)).machine es reply) :
      Exec cfg check (.sign r next) book M (.sign r xs result addr :: es) reply
  | verify (tail : Exec cfg check (next (check r sig)) book M es reply) :
      Exec cfg check (.verify r sig next) book M (.verify r sig (check r sig) :: es) reply
  | row (tail : Exec cfg check
        (next (rowM (cfg.domain app) k before doc a sig)) book M es reply) :
      Exec cfg check (.row app k before doc a sig next) book M es reply
  | append (tail : Exec cfg check (next w.ack) (w.store book app row) M es reply) :
      Exec cfg check (.append app row next) book M (.append app row w :: es) reply

variable {cfg : Config} {book : Archive} {check : Check} {n : Nat} {c : Branch}
  {app doc : Bytes} {k : Nat} {es : List Effect}

def published (app : Bytes) (k : Nat) : Published → List Report
  | .package bytes => [.published app k bytes]
  | .conflict => [.conflict]
  | .refused => [.refused]
  | .exhausted => [.exhausted]
  | _ => []

def plainReply : Reply → List Report
  | .signature sig => [.plain sig]
  | .refused => [.refused]
  | .exhausted => [.exhausted]
  | _ => []

def recovered : Recovered → List Report
  | .row package skip => [.recovered (some (package, skip))]
  | .missing => [.recovered none]
  | .closed => []

/-- On failure the publisher closes. The signer may have stopped already
or may be idle after releasing a signature that could not be filed. -/
def boundary (c : Branch) (rs : List Report) : Phase :=
  if rs.isEmpty then .stopped c else .ready c

def Matches (cfg : Config) (book : Archive) (n : Nat) (c : Branch)
    (es : List Effect) (rs : List Report) : Prop :=
  let run := Signer.run cfg.profile (Signer.resume n c) (inputs es)
  let last := run.machine.state.phase.stored
  Steps cfg false ⟨book, .ready c⟩ ⟨stored book es, boundary last rs⟩ rs (Signer.called run.outputs) ∧
    (run.machine = Signer.resume n last ∨ (rs = [] ∧ run.machine = stopped n last))

theorem accepted {before : Bytes} {r : Request}
    (h : admitM cfg.profile (cfg.domain app) (View.of (book app) k) k doc = .sign before r) :
    Admitted cfg book (.publish app k doc) := by
  constructor
  · have req := (admitted_request h).2.2
    rw [← req]
    simp only [admitM, View.of, headM_eq, digestM, bind, pure] at h
    split at h
    · split at h
      · split at h <;> contradiction
      · contradiction
    · split at h
      · rename_i fits
        cases h
        exact fits.2.2.2
      · contradiction
  · intro c w
    rw [submit_publish, h]

theorem accepted_plain {r : Request} (h : admitPlain r = true) :
    Admitted cfg book (.plain r) := by
  constructor
  · simp [admitPlain] at h
    exact h.2
  · intro c w
    rw [submit_plain, if_pos h]

theorem recover_steps (h : Exec cfg check (.recover app k) book (Signer.resume n c) es reply) :
    Matches cfg book n c es (recovered reply) := by
  cases h with
  | view tail =>
    have read : step cfg ⟨book, .ready c⟩ (.read app k) =
        (⟨book, .ready c⟩, .recovered (recover book app k)) := rfl
    simp only [Program.recover, View.of] at tail
    unfold recover at read
    cases e : (book app)[k]? <;> rw [e] at read tail <;> cases tail <;>
      exact ⟨.cons read .nil, .inl rfl⟩

theorem plain_steps (h : Exec cfg check (.plain r) book (Signer.resume n c) es reply) :
    Matches cfg book n c es (plainReply reply) := by
  unfold Program.plain at h
  split at h
  · rename_i admitted
    cases h with
    | @sign _ _ xs _ _ _ _ _ _ session tail =>
      cases tail
      obtain ⟨_, _, steps, last⟩ := signing_steps (book := book) (accepted_plain admitted) session
      simp only [Matches, inputs, List.flatMap_cons, List.flatMap_nil, List.append_nil, Job.request] at last ⊢
      generalize (Signer.run cfg.profile (Signer.resume n c) (.sign r :: xs)).machine = M at last ⊢
      cases last with
      | exhausted => exact ⟨steps, .inl rfl⟩
      | halted failed => cases failed <;> exact ⟨steps, .inr ⟨rfl, rfl⟩⟩
      | @released pl record bottom =>
        have finishPlain : step cfg ⟨book, .signed pl (.plain r) record⟩ (.finish .acknowledged) =
            (⟨book, .ready pl.burn⟩, .plain (signature cfg pl record)) := by
          simp [step, finish, bottom, signature]
        refine ⟨?_, .inl rfl⟩
        simpa only [entered, List.append_nil] using steps.append (.cons finishPlain .nil)
  · rename_i denied
    cases h
    have quiet := submit_plain cfg book c r .acknowledged
    rw [if_neg denied] at quiet
    exact ⟨.cons quiet .nil, .inl rfl⟩

/-- From the release onward, the signer is never called again. The
verified address must be the reservation, and the row of an acknowledged
write determines the exact bytes delivered. -/
private theorem after_release {pl : Plan} {record : Bytes}
    (next : k = (book app).length) (bottom : pl.remaining = [])
    (tail : Exec cfg check
      (Program.signed app k (head (cfg.domain app) (book app))
        (Job.request cfg book (.publish app k doc)) (.signature (signature cfg pl record))
        (some pl.address)) book M es reply) :
    inputs es = [] ∧
    Steps cfg false ⟨book, .signed pl (.publish app k doc) record⟩
      ⟨stored book es, boundary pl.burn (published app k reply)⟩ (published app k reply) [] := by
  subst k
  cases tail with
  | verify verified =>
    dsimp only at verified
    split at verified
    · cases verified with
      | row built =>
        cases built with
        | append filed =>
          rename_i w
          let row := makeRow (cfg.domain app) (book app) doc pl.address (signature cfg pl record)
          obtain ⟨lost, landed, ack⟩ :=
            atomic_commit cfg book pl app (book app).length doc record bottom
          have deliver := (exact_delivery cfg book pl.burn app row rfl).1
          cases w with
          | acknowledged =>
            cases filed
            exact ⟨rfl, .cons ack (.cons deliver .nil)⟩
          | uncertain saved =>
            cases filed
            cases saved
            · exact ⟨rfl, .cons lost .nil⟩
            · exact ⟨rfl, .cons landed .nil⟩
          | fenced =>
            cases filed
            exact ⟨rfl, .cons (cmd := .interrupt) rfl .nil⟩
    · cases verified
      exact ⟨rfl, .cons (cmd := .interrupt) rfl .nil⟩

theorem publish_steps
    (h : Exec cfg check (.publish app k doc) book (Signer.resume n c) es reply) :
    Matches cfg book n c es (published app k reply) := by
  cases h with
  | view read =>
    cases read with
    | admit decision =>
      have submit := submit_publish cfg book c app k doc .acknowledged
      cases choice : admitM cfg.profile (cfg.domain app) (View.of (book app) k) k doc with
      | published | conflict | refused =>
        all_goals
          rw [choice] at submit decision
          cases decision
          exact ⟨.cons submit .nil, .inl rfl⟩
      | sign before r =>
        rw [choice] at decision
        obtain ⟨next, rfl, rfl⟩ := admitted_request choice
        cases decision with
        | @sign _ _ xs _ _ _ _ _ _ session tail =>
          obtain ⟨_, _, steps, last⟩ := signing_steps (accepted choice) session
          simp only [Matches, inputs, List.flatMap_cons, List.nil_append, List.cons_append]
          generalize final : (Signer.run cfg.profile (Signer.resume n c)
            (.sign (Job.request cfg book (.publish app k doc)) :: xs)).machine = M at last tail
          cases last with
          | exhausted =>
            cases tail
            simp only [List.flatMap_nil, List.append_nil, final]
            exact ⟨steps, .inl rfl⟩
          | halted failed =>
            cases failed <;> cases tail <;> simp only [List.flatMap_nil, List.append_nil, final] <;>
              exact ⟨steps, .inr ⟨rfl, rfl⟩⟩
          | released bottom =>
            obtain ⟨none, rest⟩ := after_release next bottom tail
            unfold inputs at none
            rw [none, List.append_nil, final]
            refine ⟨?_, .inl rfl⟩
            simpa only [List.append_nil, List.nil_append] using steps.append rest

private theorem Dialogue.last (h : Dialogue p M out a xs reply addr)
    (sig : Bytes) (eq : reply = .signature sig) :
    (out :: (Signer.run p M xs).outputs).getLast? = some (.signature sig) := by
  induction h with
  | released => cases eq; rfl
  | exhausted | refused => contradiction
  | stopped failed => cases failed <;> contradiction
  | next _ _ ih =>
    simp only [Signer.run, List.getLast?_cons_cons]
    exact ih eq

/-- An exhaustive description of attempts to file a row or return a
package. A retry only reads. A new row requires the exact release and
check, even if the append will be lost or fenced. -/
def Ordered (cfg : Config) (check : Check) (book : Archive) (M : Signer.Machine)
    (app : Bytes) (k : Nat) (doc : Bytes) (es : List Effect) (reply : Published) : Prop :=
  let view := Effect.view app k (View.of (book app) k)
  let r := Job.request cfg book (.publish app k doc)
  ((∀ a row w, Effect.append a row w ∉ es) ∧
    ∀ bytes, reply = .package bytes →
      es = [view] ∧ ∃ row, (book app)[k]? = some row ∧ bytes = row.package) ∨
  ∃ xs sig addr w,
    let row := makeRow (cfg.domain app) (book app) doc addr sig
    k = (book app).length ∧
    es = [view, .sign r xs (.signature sig) (some addr), .verify r sig (some addr),
      .append app row w] ∧
    (Signer.run cfg.profile M (.sign r :: xs)).outputs.getLast? = some (.signature sig) ∧
    check r sig = some addr ∧
    (∀ bytes, reply = .package bytes → w = .acknowledged ∧ bytes = row.package)

private theorem cached {bytes : Bytes}
    (h : admitM cfg.profile (cfg.domain app) (View.of (book app) k) k doc = .published bytes) :
    ∃ row, (book app)[k]? = some row ∧ bytes = row.package := by
  apply published_only_after_commit (cfg := cfg) (s := ⟨book, .ready (.next 0)⟩)
    (cmd := .submit (.publish app k doc) .acknowledged)
  rw [submit_publish, h]

theorem publish_order (h : Exec cfg check (.publish app k doc) book M es reply) :
    Ordered cfg check book M app k doc es reply := by
  cases h with
  | view read =>
    cases read with
    | admit decision =>
      cases choice : admitM cfg.profile (cfg.domain app) (View.of (book app) k) k doc with
      | published package =>
        rw [choice] at decision
        cases decision
        exact .inl ⟨by simp, fun _ eq => by cases eq; exact ⟨rfl, cached choice⟩⟩
      | refused | conflict =>
        all_goals
          rw [choice] at decision
          cases decision
          exact .inl (by simp)
      | sign before r =>
        rw [choice] at decision
        obtain ⟨next, rfl, rfl⟩ := admitted_request choice
        subst k
        cases decision with
        | @sign _ _ xs result addr _ _ _ _ session tail =>
          cases result with
          | signature sig =>
            cases addr with
            | none => cases tail; exact .inl (by simp)
            | some addr =>
              cases tail with
              | verify verified =>
                dsimp only at verified
                split at verified
                · rename_i ok
                  cases verified with
                  | row built =>
                    cases built with
                    | append filed =>
                      rename_i w
                      refine .inr ⟨xs, sig, addr, w, rfl, ?_, Dialogue.last session sig rfl, ok, ?_⟩
                      · rw [ok]
                        cases w <;> cases filed <;> rfl
                      · cases w <;> cases filed <;> simp [Job.request, rowM_eq]
                · cases verified; exact .inl (by simp)
          | _ => cases tail <;> exact .inl (by simp)

end Cylor.Publisher
