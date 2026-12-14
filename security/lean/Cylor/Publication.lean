/-
Invariants of the executable publisher, for arbitrary interleavings of
applications, plain jobs, interruptions and both durable write outcomes.
-/
import Cylor.Publisher

namespace Cylor.Publisher

open Allocator History

def ordinal (cfg : Config) (a : List Nat) := index 0 cfg.shape a

/-- Every row extends precisely the preceding head. Documents and
signatures witness construction, not a requirement to store documents. -/
inductive Chain (cfg : Config) (app : Bytes) : List Row → Nat → Prop where
  | empty (n) : Chain cfg app [] n
  | push {xs n a m} (sig : Bytes)
      (prev : Chain cfg app xs (ordinal cfg a)) (later : ordinal cfg a < n)
      (located : Located cfg.shape a [])
      (capacity : xs.length < cfg.profile.capacity)
      (framed : Fits (context (cfg.domain app) xs.length (head (cfg.domain app) xs)))
      (fits : Fits m) :
      Chain cfg app (xs ++ [makeRow (cfg.domain app) xs m a sig]) n

theorem Chain.weaken {cfg app xs n t} (h : Chain cfg app xs n) (le : n ≤ t) :
    Chain cfg app xs t := by
  cases h with
  | empty => exact .empty _
  | push sig prev lt loc cap ctx fits =>
    exact .push sig prev (Nat.lt_of_lt_of_le lt le) loc cap ctx fits

theorem Chain.before_limit {cfg app xs n} (h : Chain cfg app xs n) :
    ∀ r ∈ xs, ordinal cfg r.address < n := by
  induction h with
  | empty => simp
  | push sig prev lt _ _ _ _ ih =>
    intro r mem
    rcases List.mem_append.mp mem with old | last
    · exact Nat.lt_trans (ih _ old) lt
    · obtain rfl := List.mem_singleton.mp last
      exact lt

def Histories (cfg : Config) (book : Archive) (n : Nat) :=
  ∀ app, Chain cfg app (book app) n

def Pending (cfg : Config) (book : Archive) : Job → Prop
  | .plain _ => True
  | .publish app k m =>
    k = (book app).length ∧ k < cfg.profile.capacity ∧ Fits app ∧
    Fits (context (cfg.domain app) k (head (cfg.domain app) (book app))) ∧ Fits m

/-- While a parent certificate can still be installed, the lower bound
on the next commit is the start of the subtree, not its burned end. -/
def frontier (cfg : Config) : Phase → Nat
  | .ready c | .stopped c | .committed c .. => cut 0 cfg.shape c
  | .reserved p _ | .signed p .. => ordinal cfg p.address

def Safe (cfg : Config) (book : Archive) : Phase → Prop
  | .ready c | .stopped c | .committed c .. => Bounded cfg.shape c
  | .reserved p job | .signed p job _ => Sound cfg.shape p ∧ Pending cfg book job

structure Valid (cfg : Config) (s : State) : Prop where
  safe : Safe cfg s.book s.phase
  histories : Histories cfg s.book (frontier cfg s.phase)

/-- Each application only gains a suffix. New commits in *all* applications
start above every previous commit for this root. -/
structure Advances (cfg : Config) (s t : State) : Prop where
  valid : Valid cfg t
  mono : frontier cfg s.phase ≤ frontier cfg t.phase
  extend : ∀ app, ∃ tail, t.book app = s.book app ++ tail ∧
    ∀ r ∈ tail, frontier cfg s.phase ≤ ordinal cfg r.address

private theorem same {cfg book ph ph'} (h : Valid cfg ⟨book, ph⟩)
    (safe : Safe cfg book ph') (le : frontier cfg ph ≤ frontier cfg ph') :
    Advances cfg ⟨book, ph⟩ ⟨book, ph'⟩ :=
  ⟨⟨safe, fun app => (h.histories app).weaken le⟩, le, fun _ => ⟨[], by simp⟩⟩

private theorem stay {cfg s} (h : Valid cfg s) : Advances cfg s s :=
  ⟨h, Nat.le_refl _, fun _ => ⟨[], by simp⟩⟩

private theorem burn {cfg : Config} {p : Plan} (hp : Sound cfg.shape p) :
    ordinal cfg p.address ≤ cut 0 cfg.shape p.burn := by
  rw [hp.skip]
  exact Nat.le_add_right ..

private theorem reserve_ok {cfg book c job} (h : Valid cfg ⟨book, .ready c⟩)
    (pending : Pending cfg book job) (w) :
    Advances cfg ⟨book, .ready c⟩ (reserve cfg book c job w).1 := by
  have ok := plan_correct (ds := cfg.shape) (c := c) h.safe
  unfold reserve
  split
  · exact stay h
  · rename_i p eq
    rw [eq] at ok
    have le : frontier cfg (.ready c) ≤ ordinal cfg p.address := Nat.le_of_eq (ok.2 0).symm
    cases w with
    | acknowledged => exact same h ⟨ok.1, pending⟩ le
    | uncertain persisted =>
      cases persisted
      · exact same h h.safe (Nat.le_refl _)
      · exact same h ok.1.burned (Nat.le_trans le (burn ok.1))

private theorem submit_ok {cfg book c} (h : Valid cfg ⟨book, .ready c⟩) (job w) :
    Advances cfg ⟨book, .ready c⟩ (submit cfg book c job w).1 := by
  cases job with
  | plain r =>
    simp only [submit]
    split
    · exact stay h
    · exact reserve_ok (job := .plain r) h trivial w
  | publish =>
    simp only [submit]
    split <;> split <;> try exact stay h
    exact reserve_ok h (by assumption) w

private theorem commit_ok {cfg book p app k m record}
    (h : Valid cfg ⟨book, .signed p (.publish app k m) record⟩)
    (bottom : p.remaining = []) (sig w) :
    Advances cfg ⟨book, .signed p (.publish app k m) record⟩
      (commit book p.burn app (makeRow (cfg.domain app) (book app) m p.address sig) w).1 := by
  obtain ⟨hp, next, cap, _, ctx, fits⟩ := h.safe
  change k = (book app).length at next
  subst k
  let row := makeRow (cfg.domain app) (book app) m p.address sig
  have lt : ordinal cfg p.address < cut 0 cfg.shape p.burn := by
    rw [hp.skip, bottom, span]
    exact Nat.lt_succ_self _
  have hist : Histories cfg (insert book app row) (cut 0 cfg.shape p.burn) := by
    intro other
    unfold insert
    split
    · subst other
      exact .push sig (h.histories app) lt (bottom ▸ hp.located) cap ctx fits
    · exact (h.histories other).weaken (Nat.le_of_lt lt)
  have ext : ∀ other, ∃ tail, insert book app row other = book other ++ tail ∧
      ∀ r ∈ tail, ordinal cfg p.address ≤ ordinal cfg r.address := by
    intro other
    unfold insert
    split
    · subst other
      exact ⟨[row], rfl, by simp [row, makeRow]⟩
    · exact ⟨[], by simp⟩
  cases w with
  | acknowledged => exact ⟨⟨hp.burned, hist⟩, Nat.le_of_lt lt, ext⟩
  | uncertain persisted =>
    cases persisted
    · exact same h hp.burned (Nat.le_of_lt lt)
    · exact ⟨⟨hp.burned, hist⟩, Nat.le_of_lt lt, ext⟩

private theorem finish_ok {cfg book p job record}
    (h : Valid cfg ⟨book, .signed p job record⟩) (w) :
    Advances cfg ⟨book, .signed p job record⟩ (finish cfg book p job record w).1 := by
  have hp : Sound cfg.shape p := h.safe.1
  unfold finish
  split
  · rename_i bottom
    cases job with
    | plain => exact same h hp.burned (burn hp)
    | publish => exact commit_ok h bottom _ w
  · rename_i parent
    have safe := hp.activated parent record
    have le : ordinal cfg p.address ≤ cut 0 cfg.shape (p.install record) :=
      Nat.le_of_eq (hp.enter parent record 0).symm
    cases w with
    | acknowledged => exact same h safe le
    | uncertain persisted =>
      cases persisted
      · exact same h hp.burned (burn hp)
      · exact same h safe le

theorem step_advances {cfg s} (h : Valid cfg s) (cmd) :
    Advances cfg s (step cfg s cmd).1 := by
  obtain ⟨book, ph⟩ := s
  cases ph <;> cases cmd <;> try exact stay h
  all_goals try exact same h h.safe (Nat.le_refl _)
  · exact submit_ok h _ _
  · exact same h h.safe.1.burned (burn h.safe.1)
  · exact finish_ok h _
  · exact same h h.safe.1.burned (burn h.safe.1)
  · simp only [step]
    split <;> exact same h h.safe (Nat.le_refl _)

theorem initial_valid (cfg) : Valid cfg initial := by
  refine ⟨?_, fun _ => .empty _⟩
  simp [initial, Safe, Bounded, Config.shape, profile, List.replicate_succ]

theorem run_advances {cfg s} (h : Valid cfg s) (cmds) :
    Advances cfg s (run cfg s cmds) := by
  induction cmds generalizing s with
  | nil => exact stay h
  | cons cmd rest ih =>
    have a := step_advances h cmd
    have b := ih a.valid
    refine ⟨b.valid, Nat.le_trans a.mono b.mono, ?_⟩
    intro app
    obtain ⟨xs, hx, lx⟩ := a.extend app
    obtain ⟨ys, hy, ly⟩ := b.extend app
    refine ⟨xs ++ ys, by rw [hx, List.append_assoc] at hy; exact hy, ?_⟩
    intro r mem
    rcases List.mem_append.mp mem with old | new
    · exact lx _ old
    · exact Nat.le_trans a.mono (ly _ new)

theorem reachable (cfg cmds) : Valid cfg (run cfg initial cmds) :=
  (run_advances (initial_valid cfg) cmds).valid

theorem contiguous (cfg cmds app) :
    let xs := (run cfg initial cmds).book app
    xs.map Row.k = List.range xs.length := by
  suffices ∀ xs n, Chain cfg app xs n → xs.map Row.k = List.range xs.length from
    this _ _ ((reachable cfg cmds).histories app)
  intro xs n h
  induction h with
  | empty => rfl
  | push _ _ _ _ _ _ _ ih => simp [ih, makeRow, List.range_succ]

theorem increasing (cfg cmds app) :
    ((run cfg initial cmds).book app).Pairwise
      (fun x y => ordinal cfg x.address < ordinal cfg y.address) := by
  suffices ∀ xs n, Chain cfg app xs n →
      xs.Pairwise (fun x y => ordinal cfg x.address < ordinal cfg y.address) from
    this _ _ ((reachable cfg cmds).histories app)
  intro xs n h
  induction h with
  | empty => exact .nil
  | push _ prev _ _ _ _ _ ih =>
    rw [List.pairwise_append]
    exact ⟨ih, by simp, fun r mem s last => by
      obtain rfl := List.mem_singleton.mp last
      exact prev.before_limit r mem⟩

/-- Also compare commits in different applications, including across a restart. -/
theorem global_order {cfg s app other r t k} (h : Valid cfg s) (cmds)
    (old : r ∈ s.book app) (fresh : (s.book other).length ≤ k)
    (new : ((run cfg s cmds).book other)[k]? = some t) :
    ordinal cfg r.address < ordinal cfg t.address := by
  obtain ⟨tail, eq, later⟩ := (run_advances h cmds).extend other
  rw [eq, List.getElem?_append_right fresh] at new
  exact Nat.lt_of_lt_of_le ((h.histories app).before_limit _ old)
    (later _ (List.mem_of_getElem? new))

/-- The entire value survives every suffix, including all failed writes. -/
theorem permanent {cfg s app r} {k : Nat} (h : Valid cfg s)
    (saved : (s.book app)[k]? = some r) (cmds) :
    ((run cfg s cmds).book app)[k]? = some r := by
  obtain ⟨tail, eq, _⟩ := (run_advances h cmds).extend app
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp saved
  rw [eq, List.getElem?_append_left lt, saved]

theorem committed_unique {cfg pre post app r t} {k : Nat}
    (first : ((run cfg initial pre).book app)[k]? = some r)
    (later : ((run cfg initial (pre ++ post)).book app)[k]? = some t) : r = t := by
  rw [run, List.foldl_append] at later
  exact Option.some.inj ((permanent (reachable cfg pre) first post).symm.trans later)

/-- A published reply, including a retry, always points to a row that
was already durable before this transition. -/
theorem published_only_after_commit {cfg s cmd app k package}
    (out : (step cfg s cmd).2 = .published app k package) :
    ∃ r, (s.book app)[k]? = some r ∧ package = r.package := by
  obtain ⟨book, ph⟩ := s
  cases ph <;> cases cmd <;> simp only [step] at out <;> try contradiction
  · simp only [submit] at out
    split at out
    · split at out
      · contradiction
      · unfold reserve at out
        split at out <;> try contradiction
        split at out <;> contradiction
    · split at out
      · rename_i r eq
        split at out
        · cases out
          exact ⟨r, eq, rfl⟩
        · contradiction
      · split at out
        · unfold reserve at out
          split at out <;> try contradiction
          split at out <;> contradiction
        · contradiction
  · unfold finish at out
    split at out
    · split at out
      · contradiction
      · unfold commit at out
        split at out <;> contradiction
    · split at out <;> contradiction
  · split at out
    · rename_i r eq
      cases out
      exact ⟨r, eq, rfl⟩
    · contradiction

/-- Equality of document bytes is sufficient for a retry. A different
document either conflicts or yields a collision between the actual frames. -/
theorem retry_binding {cfg : Config} {book : Archive} {app k m r} (c w)
    (saved : (book app)[k]? = some r)
    (framed : Fits (context (cfg.domain app) k r.before))
    (fits : Fits m) (computed : digest (cfg.domain app) k r.before m = r.digest) :
    let s : State := ⟨book, .ready c⟩
    let d := cfg.domain app
    let x := context d k r.before
    step cfg s (.submit (.publish app k m) w) = (s, .published app k r.package) ∧
    ∀ other, other ≠ m →
      step cfg s (.submit (.publish app k other) w) = (s, .conflict) ∨
      Collision d (documentInput d x m) (documentInput d x other) := by
  dsimp only
  constructor
  · rw [retry cfg book c app k m w saved, if_pos ⟨fits, computed⟩]
  intro other diff
  rw [retry cfg book c app k other w saved]
  split
  · rename_i matchDigest
    have root : Fits (cfg.domain app).root := by
      change cfg.root.val.length < 256 ^ 8
      rw [cfg.root.property]
      decide
    have fields (doc) (ok : Fits doc) :
        FitFields [(cfg.domain app).root, context (cfg.domain app) k r.before, doc] := by
      simp [FitFields, root, framed, ok]
    exact .inr ((document_binding _ _ m other (fields _ fits) (fields _ matchDigest.1)
      (computed.trans matchDigest.2.symm)).resolve_left (Ne.symm diff))
  · exact .inl rfl

/-- Start with the actual signed job. After either durable outcome that
wrote the row, run any commands and restart. Read and retry return the
original bytes without a new call, even at physical exhaustion. -/
theorem restart_exact {cfg book p app k m record}
    (h : Valid cfg ⟨book, .signed p (.publish app k m) record⟩)
    (bottom : p.remaining = []) (w : Write) (written : w ≠ .uncertain false)
    (rest : List Command) (reservation : Write) :
    let s : State := ⟨book, .signed p (.publish app k m) record⟩
    let d := cfg.domain app
    let sig := cfg.profile.toByte :: (p.parents.flatten ++ record)
    let r := makeRow d (book app) m p.address sig
    let t := run cfg (step cfg s (.finish w)).1 (rest ++ [.interrupt, .restart])
    (t.book app)[k]? = some r ∧
    step cfg t (.read app k) = (t, .recovered (some r.pair)) ∧
    step cfg t (.submit (.publish app k m) reservation) = (t, .published app k r.package) ∧
    ∀ other, other ≠ m →
      step cfg t (.submit (.publish app k other) reservation) = (t, .conflict) ∨
      Collision d (documentInput d (context d k r.before) m)
        (documentInput d (context d k r.before) other) := by
  obtain ⟨_, next, _, _, ctx, fits⟩ := h.safe
  change k = (book app).length at next
  subst k
  let s : State := ⟨book, .signed p (.publish app (book app).length m) record⟩
  let sig := cfg.profile.toByte :: (p.parents.flatten ++ record)
  let r := makeRow (cfg.domain app) (book app) m p.address sig
  let u := (step cfg s (.finish w)).1
  let t := run cfg u rest
  have saved : (u.book app)[(book app).length]? = some r := by
    have eq : u.book = insert book app r := by
      cases w with
      | acknowledged => simp [u, s, step, finish, bottom, commit, r, sig]
      | uncertain persisted =>
        cases persisted
        · exact False.elim (written rfl)
        · simp [u, s, step, finish, bottom, commit, stop, r, sig]
    simp [eq, insert, List.getElem?_concat_length]
  have kept := permanent (step_advances h (.finish w)).valid saved rest
  have restart (state : State) (cmds) :
      run cfg state (cmds ++ [.interrupt, .restart]) =
        ⟨(run cfg state cmds).book, .ready (run cfg state cmds).phase.stored⟩ := by
    rw [run, List.foldl_append]
    rfl
  dsimp only
  rw [restart]
  exact ⟨kept, recover_exact cfg t.book t.phase.stored _ _ kept,
    retry_binding (cfg := cfg) (m := m) t.phase.stored reservation kept ctx fits rfl⟩

end Cylor.Publisher
