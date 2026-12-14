/-
Individual signing transactions, including a prefix of a request cut
short by a failed port. The store knows which writes landed. The running
service sees only Outcome.ack, exactly as in Session and Program.filed.
-/
import Cylor.ServiceTransactions

namespace Cylor.Service

open Allocator (Plan Branch plan here descend)
open Publisher (Job Admitted Outcome Write)
open Backend (Config)

/-- A write under the current owner. A fence is a separate port
response because the old session cannot say who owns the store now. -/
def outcome : Write → Outcome
  | .acknowledged => .acknowledged
  | .uncertain b => .uncertain b

/-- The very first position of an installed slot. The search descends
through every ancestor, even one that has no more free positions. -/
private theorem child_plan {ds : List Nat} {c : Branch} {p : Plan}
    (positive : ∀ b ∈ ds, 0 < b) (chosen : plan ds c = some p)
    (parent : p.remaining ≠ []) (record : Bytes) :
    ∃ q, plan ds (p.install record) = some q ∧ q.address = p.address ++ [0] ∧
      q.parents = p.parents ++ [record] := by
  induction ds generalizing c p with
  | nil => contradiction
  | cons b bs ih =>
    have fresh {i} (got : here b bs i = some p) :
        ∃ q, plan (b :: bs) (p.install record) = some q ∧ q.address = p.address ++ [0] ∧
          q.parents = p.parents ++ [record] := by
      unfold here at got
      split at got <;> simp at got
      subst p
      cases bs with
      | nil => exact False.elim (parent rfl)
      | cons w ws =>
        have pos := positive w (by simp)
        simp [plan, here, pos, descend]
    cases c with
    | next i => exact fresh chosen
    | active i cert child =>
      simp only [plan] at chosen
      cases e : plan bs child with
      | none => rw [e] at chosen; exact fresh chosen
      | some q =>
        rw [e] at chosen
        simp only [Option.some.injEq] at chosen
        subst p
        obtain ⟨r, h, addr, certs⟩ := ih (fun x hx => positive x (by simp [hx])) e parent
        exact ⟨descend i cert r, by simp [descend, plan, h], by simp [descend, addr],
          by simp [descend, certs]⟩

namespace Protected

/-- The volatile part of a held request. The database still contains
the burn in both the reserved and signed phases. -/
def during (s : Protected) (ph : Publisher.Phase) (calling := false) : Backend.State :=
  { held s.owner s.reader ⟨s.book, ph⟩ with calling }

def reserve (s : Protected) (p : Plan) (job : Job) (w : Write) : Backend.Result :=
  match Signer.afterCommit (outcome w).ack with
  | .ok _ => (s.during (.reserved p job), .publisher (.reserved p.address))
  | .error _ => s.settle { s with branch := p.burn } (.publisher (.reserved p.address)) w

def activate (s : Protected) (p : Plan) (record : Bytes) (w : Write) : Backend.Result :=
  { s with branch := p.burn }.settle { s with branch := p.install record }
    (.publisher .activated) w

/-- The ledger port appends the entire row or leaves the old book.
The new bytes are still withheld on acknowledgement. -/
def commit (s : Protected) (app : Bytes) (row : Publisher.Row) (w : Write) : Backend.Result :=
  let next := { s with book := (outcome w).store s.book app row }
  match (outcome w).ack with
  | .acknowledged => (next.during (.committed s.branch app row.k), .publisher .committed)
  | _ => (next.model .stopped, .publisher .stopped)

variable (s : Protected) (cfg : Config) {p : Plan} {job : Job}

/-- Admission comes from Publisher.accepted or accepted_plain. The
signer asks the store to replace exactly this branch by the burn. -/
theorem reservation_step (ok : Admitted cfg.signer s.book job)
    (chosen : plan cfg.signer.shape s.branch = some p) (w : Write) :
    let request := job.request cfg.signer s.book
    let start := Signer.resume s.owner.generation s.branch
    (Signer.step cfg.signer.profile start (.sign request)).output = .persist p.burn ∧
    Backend.step cfg s.ready (.request s.owner (.submit job w)) =
      s.reserve p job w := by
  constructor
  · change plan (Signer.shape cfg.signer.profile) s.branch = some p at chosen
    simp [Signer.step, Signer.choose, Signer.resume, Signing.admissible, ok.fits.1, ok.fits.2,
      Signer.allocate, chosen]
  · have submit : Backend.step cfg s.ready (.request s.owner (.submit job w)) =
        let r := Publisher.step cfg.signer s.ready.publisher (.submit job w)
        (held s.owner s.reader r.1, .publisher r.2) := by
      simp [ready, model, held, Backend.step]; rfl
    rw [submit]
    change (held _ _ (Publisher.step _ ⟨s.book, .ready s.branch⟩ _).1,
      Backend.Report.publisher (Publisher.step _ ⟨s.book, .ready s.branch⟩ _).2) = _
    rw [ok.reserve]
    simp only [Publisher.reserve, chosen]
    cases w with
    | uncertain b => cases b <;> rfl
    | _ => rfl

/-- The IO driver receives this continuation only on acknowledgement.
Neither a lost write nor a lost answer can return a machine to drive. -/
theorem acknowledged_only (out : Outcome) (input : Signer.Input) :
    Signer.afterCommit out.ack = .ok input ↔
      out = .acknowledged ∧ input = .wrote .acknowledged := by
  cases out <;> simp [Signer.afterCommit, Publisher.Outcome.ack, eq_comm]

/-- The exact call emitted by the live machine after an acknowledged
write consumes the service's single permission before any result exists. -/
theorem entry_authorized (p : Plan) (job : Job) :
    let request := job.request cfg.signer s.book
    let M : Signer.Machine := ⟨⟨s.owner.generation, .reserved p request⟩, .reserved request⟩
    let start := s.during (.reserved p job)
    let call := p.call request
    (Signer.step cfg.signer.profile M .enter).output = .call call ∧
    Backend.step cfg start (.request s.owner .enter) =
      ({ start with calling := true }, .publisher (.invoked call)) ∧
    start.owner = s.owner ∧ start.retired = false ∧ start.calling = false ∧
    Publisher.pending cfg.signer start.publisher = some call ∧
    Backend.step cfg { start with calling := true } (.request s.owner .enter) =
      ({ start with calling := true }, .publisher .refused) := by
  dsimp only
  have entry : Backend.step cfg (s.during (.reserved p job)) (.request s.owner .enter) =
      (s.during (.reserved p job) true, .publisher (.invoked (p.call (job.request cfg.signer s.book)))) := by
    simp [during, held, Backend.step]; rfl
  obtain ⟨owner, live, idle, pending, _⟩ := Backend.entry_authorized _ _ _ _ _ entry
  exact ⟨rfl, entry, owner.symm, live, idle, pending, by simp [during, held, Backend.step]; rfl⟩

/-- Follow the actual reservation callback through XMSS entry. The
prepared request determines both the call and the permission consumed.
A different actor cannot use that permission. -/
theorem enter_after_commit (job : Job) (chosen : plan cfg.signer.shape s.branch = some p)
    (w : Write) (input) (resume : Signer.afterCommit (outcome w).ack = .ok input) :
    let r := job.request cfg.signer s.book
    let M : Signer.Machine := ⟨⟨s.owner.generation, .idle s.branch⟩, .reserving r⟩
    let reserved := Signer.step cfg.signer.profile M input
    let start := (s.reserve p job w).1
    w = .acknowledged ∧ reserved.output = .reserved p.address ∧
      reserved.machine.state.phase.stored = p.burn ∧
      (Signer.step cfg.signer.profile reserved.machine .enter).output = .call (p.call r) ∧
      Backend.step cfg start (.request s.owner .enter) =
        ({ start with calling := true }, .publisher (.invoked (p.call r))) ∧
      ∀ actor, actor ≠ s.owner →
        Backend.step cfg start (.request actor .enter) = (start, .publisher .refused) := by
  obtain ⟨ack, rfl⟩ := (acknowledged_only (outcome w) input).mp resume
  cases w
  case uncertain => contradiction
  have entry := s.entry_authorized cfg p job
  change plan (Signer.shape cfg.signer.profile) s.branch = some p at chosen
  refine ⟨rfl, ?_, ?_, ?_, entry.2.1, fun actor h => Backend.stale_refused _ _ _ _ rfl h⟩
  all_goals simp [Signer.step, Signer.choose, chosen, Allocator.run, Allocator.step,
    Allocator.Phase.stored]

/-- A call lost inside XMSS needs no invented return or result. -/
theorem lost_call (p : Plan) (job : Job) :
    Path cfg s.owner (s.during (.reserved p job))
      ({ s with branch := p.burn }.model .stopped) [] [p.call (job.request cfg.signer s.book)] :=
  .request (s.entry_authorized cfg p job).2.1 (.interrupt rfl .nil)

theorem activation_step (job : Job) (parent : p.remaining ≠ []) (record : Bytes) (w : Write) :
    let r := job.request cfg.signer s.book
    let M : Signer.Machine := ⟨⟨s.owner.generation, .reserved p r⟩, .calling r⟩
    (Signer.step cfg.signer.profile M (.returned record)).output = .persist (p.install record) ∧
    Backend.step cfg (s.during (.reserved p job) true) (.request s.owner (.returned record)) =
      (s.during (.signed p job record), .withheld) ∧
    Backend.step cfg (s.during (.signed p job record)) (.request s.owner (.finish w)) =
      s.activate p record w := by
  refine ⟨by simp [Signer.step, Signer.choose, parent], by simp [during, held, Backend.step]; rfl, ?_⟩
  simp [during, held, Backend.step]
  change (held _ _ (Publisher.finish cfg.signer s.book p job record w).1,
    Backend.Report.publisher (Publisher.finish cfg.signer s.book p job record w).2) = _
  simp only [Publisher.finish, if_neg parent]
  cases w with
  | uncertain b => cases b <;> rfl
  | _ => rfl

/-- An acknowledged activation immediately asks for the next burn.
The model takes finish, then submit of the same job. Even a request by
the same owner cannot pass the held gate between those steps. -/
theorem continue_job (ok : Admitted cfg.signer s.book job)
    (chosen : plan cfg.signer.shape s.branch = some p) (parent : p.remaining ≠ [])
    (record : Bytes) (w : Write) :
    let r := job.request cfg.signer s.book
    let M : Signer.Machine := ⟨⟨s.owner.generation, .signed p record⟩, .activating r⟩
    let next := Signer.step cfg.signer.profile M (.wrote .acknowledged)
    let child := { s with branch := p.install record }
    ∃ q : Plan, q.address = p.address ++ [0] ∧ q.parents = p.parents ++ [record] ∧
      next.output = .persist q.burn ∧ Signer.upcoming cfg.signer.profile next.machine = some (q, r) ∧
      Backend.step cfg (s.during (.signed p job record)) (.request s.owner (.finish .acknowledged)) =
        (child.ready, .publisher .activated) ∧
      (∀ actor, admit false (.live s.owner) id actor = .error .busy) ∧
      Backend.step cfg child.ready (.request s.owner (.submit job w)) =
        child.reserve q job w := by
  have positive : ∀ b ∈ cfg.signer.shape, 0 < b := by
    intro b h
    simp [Publisher.Config.shape, Allocator.profile] at h
    subst b
    exact Nat.pow_pos (by decide)
  obtain ⟨q, found, first, parents⟩ := child_plan positive chosen parent record
  have finish := (s.activation_step cfg job parent record .acknowledged).2.2
  let child := { s with branch := p.install record }
  have submit := (child.reservation_step cfg ok found w).2
  refine ⟨q, first, parents, ?_, ?_, finish, fun _ => rfl, submit⟩
  all_goals
    change plan (Signer.shape cfg.signer.profile) (p.install record) = some q at found
    simp [Signer.step, Signer.choose, parent, Signer.allocate, found, Signer.upcoming,
      Allocator.run, Allocator.step]

/-- The bottom record yields the exact signature in both programs.
Only the plain job can release it immediately. -/
theorem bottom_step (job : Job) (bottom : p.remaining = []) (record : Bytes) :
    let r := job.request cfg.signer s.book
    let M : Signer.Machine := ⟨⟨s.owner.generation, .reserved p r⟩, .calling r⟩
    (Signer.step cfg.signer.profile M (.returned record)).output =
      .signature (Publisher.signature cfg.signer p record) ∧
    Backend.step cfg (s.during (.reserved p job) true) (.request s.owner (.returned record)) =
      (s.during (.signed p job record), .withheld) := by
  exact ⟨by simp [Signer.step, Signer.choose, bottom, Publisher.signature],
    by simp [during, held, Backend.step]; rfl⟩

theorem plain_step (request) (bottom : p.remaining = []) (record : Bytes) :
    Backend.step cfg (s.during (.signed p (.plain request) record))
        (.request s.owner (.finish .acknowledged)) =
      ({ s with branch := p.burn }.ready, .publisher (.plain (Publisher.signature cfg.signer p record))) := by
  simp [during, held, Backend.step]
  change (held _ _ (Publisher.finish cfg.signer s.book p (.plain request) record .acknowledged).1,
    Backend.Report.publisher (Publisher.finish cfg.signer s.book p (.plain request) record .acknowledged).2) = _
  simp only [Publisher.finish, if_pos bottom]
  rfl

/-- After verification at the reserved address the executable builds
this row with rowM. Both unconfirmed outcomes withhold the row.
Acknowledgement records only the delivery key. -/
theorem commit_step (app doc : Bytes) (bottom : p.remaining = []) (record : Bytes)
    (w : Write) :
    let rows := s.book app
    let d := cfg.signer.domain app
    let sig := Publisher.signature cfg.signer p record
    let row := Publisher.rowM d rows.length (Publisher.head d rows) doc p.address sig
    let job := Job.publish app rows.length doc
    Backend.step cfg (s.during (.signed p job record)) (.request s.owner (.finish w)) =
      { s with branch := p.burn }.commit app row w ∧
    (Publisher.Program.filed row (outcome w).ack = .done (.package row.package) ↔
      w = .acknowledged) := by
  constructor
  · let job := Job.publish app (s.book app).length doc
    let f := Publisher.finish cfg.signer s.book p job record w
    simp [during, held, Backend.step]
    change (held s.owner s.reader f.1, Backend.Report.publisher f.2) = _
    simp only [f, job, Publisher.finish, if_pos bottom]
    cases w with
    | uncertain b => cases b <;> rfl
    | _ => rfl
  · cases w <;> simp [Publisher.Program.filed, Publisher.Outcome.ack, outcome]

/-- A replaced signer receives no continuation and releases no package.
Its stale request changes nothing at the *current* authority. After the
supervisor fences all workers, recovery advances the generation in the
trusted load, independently of the generation the loser remembers. -/
theorem fenced (old : Backend.Owner) (stale : old ≠ s.owner) (action : Backend.Action)
    (row : Publisher.Row) (facts : Backend.Evidence)
    (trusted : recovery (α := Unit) .stopped facts = .ok ()) :
    let next := successor s.owner s.owner.principal
    Signer.afterCommit .fenced = .error .lostOwnership ∧
    Publisher.Program.filed row .fenced = .done .lostOwnership ∧
    Backend.step cfg s.ready (.request old action) = (s.ready, .publisher .refused) ∧
    Backend.step cfg (s.model .stopped) (.recover facts .acknowledged) =
      ({ s with owner := next }.ready, .owner next) := by
  refine ⟨rfl, rfl, Backend.stale_refused _ _ _ _ rfl stale, ?_⟩
  rw [s.recover_step, recover, trusted]
  rfl

/-- The post-commit read must return the entire pair from the inserted row. -/
theorem delivery_step (app : Bytes) (row : Publisher.Row) (atEnd : row.k = (s.book app).length) :
    let next := { s with book := Publisher.insert s.book app row }
    Publisher.recover next.book app row.k = some row.pair ∧
    Backend.step cfg (next.during (.committed s.branch app row.k)) (.request s.owner .deliver) =
      (next.ready, .publisher (.published app row.k row.package)) := by
  obtain ⟨send, read⟩ := Publisher.exact_delivery cfg.signer s.book s.branch app row atEnd
  refine ⟨read, ?_⟩
  simp [during, held, Backend.step]
  let saved : Publisher.State :=
    ⟨Publisher.insert s.book app row, .committed s.branch app row.k⟩
  change (held s.owner s.reader (Publisher.step cfg.signer saved .deliver).1,
    Backend.Report.publisher (Publisher.step cfg.signer saved .deliver).2) = _
  unfold saved
  rw [send]
  rfl

end Protected
end Cylor.Service
