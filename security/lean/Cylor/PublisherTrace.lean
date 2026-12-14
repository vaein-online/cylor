/-
History revision 2, publication. Every entry of the executable publisher
into XMSS is a call of one allocator trace, so the v3 signing log exists
for each run. Every history statement in that log names the next index
and current head of its application. Plain jobs cannot make one.
-/
import Cylor.Publication
import Cylor.TraceSigner
import Cylor.Policy

namespace Cylor.Publisher

open Allocator History

/-- Entry into XMSS, whatever becomes of the result. -/
def entered : Report → List Call
  | .invoked q => [q]
  | _ => []

/-- All entries of a run, oldest first. -/
def calls (cfg : Config) (s : State) : List Command → List Call
  | [] => []
  | cmd :: rest => entered (step cfg s cmd).2 ++ calls cfg (step cfg s cmd).1 rest

/-- The allocator's view of the publisher. A committed row that awaits
delivery leaves the allocator idle. -/
def shadow (cfg : Config) (s : State) : Allocator.Phase :=
  match s.phase with
  | .ready c | .committed c .. => .idle c
  | .reserved p job => .reserved p (job.request cfg s.book)
  | .signed p _ record => .signed p record
  | .stopped c => .stopped c

private theorem record_append (r : Allocator.Report) (xs ys : List Call) :
    Allocator.record r (xs ++ ys) = Allocator.record r xs ++ ys := by
  cases r <;> rfl

private theorem run_append (ds : List Nat) (s : Allocator.State) (es fs : List Event) :
    Allocator.run ds s (es ++ fs) =
      ((Allocator.run ds (Allocator.run ds s es).1 fs).1,
        (Allocator.run ds s es).2 ++ (Allocator.run ds (Allocator.run ds s es).1 fs).2) := by
  induction es generalizing s with
  | nil => simp [Allocator.run]
  | cons e es ih =>
    rw [List.cons_append]
    simp only [Allocator.run, ih, record_append]

/-- Some allocator events take the shadow of `s` to the shadow of the
result and record exactly the entries of this publisher step. -/
private def Simulated (cfg : Config) (n : Nat) (s : State) (out : Result) : Prop :=
  ∃ es n', (∀ e ∈ es, Signing.admissible e = true) ∧
    Allocator.run cfg.shape ⟨n, shadow cfg s⟩ es = (⟨n', shadow cfg out.1⟩, entered out.2)

private theorem quiet {cfg : Config} {n : Nat} {s : State} {out : Result}
    (same : shadow cfg out.1 = shadow cfg s) (silent : entered out.2 = []) :
    Simulated cfg n s out :=
  ⟨[], n, by simp, by simp [Allocator.run, same, silent]⟩

private theorem reserve_simulated (cfg : Config) (book : Archive) (c : Branch) (job : Job)
    (w : Write) (n : Nat)
    (fits : Fits (job.request cfg book).context ∧ Fits (job.request cfg book).message) :
    Simulated cfg n ⟨book, .ready c⟩ (reserve cfg book c job w) := by
  unfold reserve
  cases chosen : plan cfg.shape c with
  | none => exact quiet rfl rfl
  | some p =>
    cases w with
    | acknowledged =>
      refine ⟨[⟨n, .reserve (job.request cfg book)⟩], n, ?_, ?_⟩
      · simp [Signing.admissible, fits]
      · simp [Allocator.run, Allocator.step, shadow, chosen, entered, Allocator.record]
    | uncertain persisted =>
      cases persisted
      · refine ⟨[⟨n, .interrupt⟩], n + 1, by simp [Signing.admissible], ?_⟩
        simp [Allocator.run, Allocator.step, shadow, stop, entered, Allocator.record,
          Allocator.Phase.stored]
      · refine ⟨[⟨n, .reserve (job.request cfg book)⟩, ⟨n, .interrupt⟩], n + 1, ?_, ?_⟩
        · simp [Signing.admissible, fits]
        · simp [Allocator.run, Allocator.step, shadow, chosen, stop, entered, Allocator.record,
            Allocator.Phase.stored]

private theorem step_simulated (cfg : Config) (s : State) (cmd : Command) (n : Nat) :
    Simulated cfg n s (step cfg s cmd) := by
  obtain ⟨book, ph⟩ := s
  cases cmd with
  | interrupt =>
    refine ⟨[⟨n, .interrupt⟩], n + 1, by simp [Signing.admissible], ?_⟩
    cases ph <;>
      simp [Allocator.run, Allocator.step, step, shadow, stop, entered, Allocator.record,
        Allocator.Phase.stored, Phase.stored]
  | restart =>
    cases ph with
    | stopped c =>
      refine ⟨[⟨n, .recover⟩], n, by simp [Signing.admissible], ?_⟩
      simp [Allocator.run, Allocator.step, step, shadow, entered, Allocator.record]
    | _ => exact quiet rfl rfl
  | read app k => cases ph <;> exact quiet rfl rfl
  | invoke record =>
    cases ph with
    | reserved p job =>
      refine ⟨[⟨n, .invoke record⟩], n, by simp [Signing.admissible], ?_⟩
      simp [Allocator.run, Allocator.step, step, shadow, entered, Allocator.record]
    | _ => exact quiet rfl rfl
  | deliver =>
    cases ph with
    | committed c app k =>
      simp only [step]
      split
      · exact quiet rfl rfl
      · refine ⟨[⟨n, .interrupt⟩], n + 1, by simp [Signing.admissible], ?_⟩
        simp [Allocator.run, Allocator.step, shadow, stop, entered, Allocator.record,
          Allocator.Phase.stored]
    | _ => exact quiet rfl rfl
  | submit job w =>
    cases ph with
    | ready c =>
      cases job with
      | plain r =>
        simp only [step, submit]
        split
        · exact quiet rfl rfl
        · rename_i admitted
          have ok : reserved r.context = false ∧ Fits r.context ∧ Fits r.message := by
            simpa using admitted
          exact reserve_simulated cfg book c (.plain r) w n ok.2
      | publish app k m =>
        simp only [step, submit]
        split
        · split <;> exact quiet rfl rfl
        · split
          · rename_i admitted
            exact reserve_simulated cfg book c (.publish app k m) w n
              ⟨admitted.2.2.2.1, admitted.2.2.2.2⟩
          · exact quiet rfl rfl
    | _ => exact quiet rfl rfl
  | finish w =>
    cases ph with
    | signed p job record =>
      have delivered : Simulated cfg n ⟨book, .signed p job record⟩
          (⟨book, .ready (if p.remaining = [] then p.burn else p.install record)⟩,
            .activated) := by
        refine ⟨[⟨n, .finish⟩], n, by simp [Signing.admissible], ?_⟩
        by_cases bottom : p.remaining = [] <;>
          simp [Allocator.run, Allocator.step, shadow, entered, Allocator.record, bottom]
      have burned (next : Archive) : Simulated cfg n ⟨book, .signed p job record⟩
          (stop next p.burn) := by
        refine ⟨[⟨n, .interrupt⟩], n + 1, by simp [Signing.admissible], ?_⟩
        simp [Allocator.run, Allocator.step, shadow, stop, entered, Allocator.record,
          Allocator.Phase.stored]
      simp only [step, finish]
      split
      · rename_i bottom
        rw [if_pos bottom] at delivered
        cases job with
        | plain r => exact delivered
        | publish app k m =>
          simp only [commit]
          cases w with
          | acknowledged => exact delivered
          | uncertain persisted => cases persisted <;> exact burned _
      · rename_i parent
        rw [if_neg parent] at delivered
        cases w with
        | acknowledged => exact delivered
        | uncertain persisted =>
          cases persisted
          · exact burned _
          · refine ⟨[⟨n, .finish⟩, ⟨n, .interrupt⟩], n + 1, by simp [Signing.admissible], ?_⟩
            simp [Allocator.run, Allocator.step, shadow, stop, entered, Allocator.record,
              Allocator.Phase.stored, parent]
    | _ => exact quiet rfl rfl

private theorem run_simulated (cfg : Config) (s : State) (cmds : List Command) (n : Nat) :
    ∃ es n', (∀ e ∈ es, Signing.admissible e = true) ∧
      Allocator.run cfg.shape ⟨n, shadow cfg s⟩ es =
        (⟨n', shadow cfg (run cfg s cmds)⟩, calls cfg s cmds) := by
  induction cmds generalizing s n with
  | nil => exact ⟨[], n, by simp, rfl⟩
  | cons cmd rest ih =>
    obtain ⟨es, mid, ok, first⟩ := step_simulated cfg s cmd n
    obtain ⟨fs, last, fine, second⟩ := ih (step cfg s cmd).1 mid
    refine ⟨es ++ fs, last, ?_, ?_⟩
    · intro e mem
      rcases List.mem_append.mp mem with old | new
      · exact ok e old
      · exact fine e new
    · rw [run_append, first]
      simp only [second, calls]
      rfl

/-- **The publisher is a v3 signer.** Its entries into XMSS are exactly
the calls of an admissible allocator trace from key generation, so
`Signing.honest` gives the signing log of every publisher run. -/
theorem trace (cfg : Config) (cmds : List Command) :
    ∃ t : Signing.Trace, Signing.calls cfg.profile t = calls cfg initial cmds := by
  obtain ⟨es, n, ok, eq⟩ := run_simulated cfg initial cmds 0
  refine ⟨⟨es, List.all_eq_true.mpr ok⟩, ?_⟩
  exact congrArg Prod.snd eq

/-! What each entry says about history. -/

/-- A plain job in flight passed the filter on reserved contexts. -/
def Unreserved : Phase → Prop
  | .reserved _ (.plain r) | .signed _ (.plain r) _ => reserved r.context = false
  | _ => True

private theorem reserve_unreserved (cfg : Config) (book : Archive) (c : Branch) (job : Job)
    (w : Write) (ok : ∀ r, job = .plain r → reserved r.context = false) :
    Unreserved (reserve cfg book c job w).1.phase := by
  unfold reserve
  split
  · trivial
  · cases w with
    | acknowledged =>
      cases job with
      | plain r => exact ok r rfl
      | publish => trivial
    | uncertain persisted => cases persisted <;> trivial

theorem step_unreserved {cfg : Config} {s : State} (h : Unreserved s.phase) (cmd : Command) :
    Unreserved (step cfg s cmd).1.phase := by
  obtain ⟨book, ph⟩ := s
  cases ph <;> cases cmd <;> try exact h
  all_goals try trivial
  · rename_i c job w
    simp only [step, submit]
    cases job with
    | plain r =>
      dsimp only
      split
      · trivial
      · rename_i admitted
        refine reserve_unreserved cfg book c _ w ?_
        intro r' eq
        cases eq
        simpa using (Bool.or_eq_false_iff.mp (Bool.not_eq_true _ ▸ admitted)).1
    | publish app k m =>
      dsimp only
      split
      · split <;> trivial
      · split
        · exact reserve_unreserved cfg book c _ w (fun _ eq => by cases eq)
        · trivial
  · rename_i p job record
    cases job <;> exact h
  · rename_i p job record w
    simp only [step, finish]
    split
    · cases job with
      | plain => trivial
      | publish =>
        simp only [commit]
        cases w with
        | acknowledged => trivial
        | uncertain persisted => cases persisted <;> trivial
    · cases w with
      | acknowledged => trivial
      | uncertain persisted => cases persisted <;> trivial
  · simp only [step]
    split <;> trivial

/-- An invocation report comes only from a reserved job, with the request
computed from the book at that moment. -/
theorem invoked_reserved {cfg : Config} {s : State} {cmd : Command} {q : Call}
    (out : (step cfg s cmd).2 = .invoked q) :
    ∃ p job, s.phase = .reserved p job ∧ q = p.call (job.request cfg s.book) := by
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
      · split at out <;> contradiction
      · split at out
        · unfold reserve at out
          split at out <;> try contradiction
          split at out <;> contradiction
        · contradiction
  · cases out
    exact ⟨_, _, rfl, rfl⟩
  · unfold finish at out
    split at out
    · split at out
      · contradiction
      · unfold commit at out
        split at out <;> contradiction
    · split at out <;> contradiction
  · split at out <;> contradiction

/-- What one bottom entry says, read against a book that holds every row
committed before the call. Its context is unreserved, or it names an
index of one application and the head of the rows below that index. -/
def Recorded (cfg : Config) (book : Archive) (q : Call) : Prop :=
  ∀ x M, q.document = some ⟨x, M⟩ →
    reserved x = false ∨
    ∃ app k, k ≤ (book app).length ∧ k < cfg.profile.capacity ∧ Fits x ∧ Fits M ∧
      x = context (cfg.domain app) k (head (cfg.domain app) ((book app).take k))

private theorem Recorded.later {cfg : Config} {book next : Archive} {q : Call}
    (h : Recorded cfg book q) (grown : ∀ app, ∃ tail, next app = book app ++ tail) :
    Recorded cfg next q := by
  intro x M doc
  rcases h x M doc with plain | ⟨app, k, le, cap, fx, fM, eq⟩
  · exact .inl plain
  · obtain ⟨tail, ext⟩ := grown app
    refine .inr ⟨app, k, ?_, cap, fx, fM, ?_⟩
    · rw [ext, List.length_append]
      omega
    · rw [ext, List.take_append_of_le_length le]
      exact eq

private theorem step_recorded {cfg : Config} {s : State} {cmd : Command}
    (valid : Valid cfg s) (plain : Unreserved s.phase) :
    ∀ q ∈ entered (step cfg s cmd).2, Recorded cfg s.book q := by
  intro q mem
  cases out : (step cfg s cmd).2 <;> rw [out] at mem <;> simp only [entered] at mem <;>
    try contradiction
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨p, job, phase, rfl⟩ := invoked_reserved out
  obtain ⟨book, ph⟩ := s
  change ph = .reserved p job at phase
  subst ph
  intro x M doc
  by_cases bottom : p.remaining = []
  · simp only [Plan.call, bottom, if_true, Option.some.injEq] at doc
    cases job with
    | plain r =>
      left
      have clear : reserved r.context = false := plain
      have same : r.context = x := congrArg Request.context doc
      rw [← same]
      exact clear
    | publish app k m =>
      right
      obtain ⟨_, next, cap, _, framed, fits⟩ := valid.safe
      change k = (book app).length at next
      simp only [Job.request] at doc
      have ctx := congrArg Request.context doc
      have msg := congrArg Request.message doc
      simp only at ctx msg
      subst k
      refine ⟨app, (book app).length, Nat.le_refl _, cap, ctx ▸ framed, msg ▸ fits, ?_⟩
      rw [List.take_length]
      exact ctx.symm
  · simp [Plan.call, bottom] at doc

/-- Every entry of a run, read against the final book. -/
theorem calls_recorded {cfg : Config} {s : State} (valid : Valid cfg s)
    (plain : Unreserved s.phase) (cmds : List Command) :
    ∀ q ∈ calls cfg s cmds, Recorded cfg (run cfg s cmds).book q := by
  induction cmds generalizing s with
  | nil => simp [calls]
  | cons cmd rest ih =>
    intro q mem
    simp only [calls, List.mem_append] at mem
    rcases mem with now | later
    · refine (step_recorded valid plain q now).later fun app => ?_
      obtain ⟨tail, eq, _⟩ := (run_advances valid (cmd :: rest)).extend app
      exact ⟨tail, eq⟩
    · exact ih (step_advances valid cmd).valid (step_unreserved plain cmd) q later

/-- The claim a committed row adds to its application's history. -/
def Row.claim (r : Row) : Claim := ⟨pathEnc r.address, r.digest⟩

private theorem fixed_fits (x : Signing.Fixed 64) : Fits x.val := by
  unfold Fits
  rw [x.property]
  decide

private theorem located_length {ds a r : List Nat} (h : Located ds a r) :
    a.length ≤ ds.length := by
  induction h with
  | here => simp
  | down _ _ ih => simpa using ih

/-- The head after the first `k` rows is the run of their claims from
genesis. -/
theorem Chain.opening {cfg : Config} {app : Bytes} {xs : List Row} {n : Nat}
    (h : Chain cfg app xs n) (k : Nat) :
    head (cfg.domain app) (xs.take k) =
      History.run (cfg.domain app) 0 (genesis (cfg.domain app)) ((xs.map Row.claim).take k) := by
  induction h generalizing k with
  | empty => simp [head, History.run]
  | @push xs n a m sig _ _ _ _ _ _ ih =>
    by_cases le : k ≤ xs.length
    · rw [List.map_append, List.take_append_of_le_length le,
        List.take_append_of_le_length (by simpa using le)]
      exact ih k
    · have whole := ih xs.length
      rw [List.take_length, ← List.length_map (f := Row.claim), List.take_length] at whole
      rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega),
        List.map_append, History.run_append, ← whole]
      simp [head, makeRow, History.run, Row.claim, digest]

/-- Every step frame of a committed history is canonically framed. -/
theorem Chain.fits {cfg : Config} {app : Bytes} {xs : List Row} {n : Nat}
    (h : Chain cfg app xs n) :
    fitsRun (cfg.domain app) 0 (genesis (cfg.domain app)) (xs.map Row.claim) := by
  induction h with
  | empty => trivial
  | @push xs n a m sig prev _ located _ framed _ ih =>
    have whole := prev.opening xs.length
    rw [List.take_length, ← List.length_map (f := Row.claim), List.take_length] at whole
    rw [List.map_append, fitsRun_append]
    refine ⟨ih, ?_⟩
    rw [Nat.zero_add, List.length_map, ← whole]
    have inner := F_fits framed
    have depth : a.length ≤ 16 := by
      have := located_length located
      simp only [Config.shape, profile, List.length_replicate] at this
      have := cfg.profile.high.isLt
      omega
    refine ⟨⟨inner, ?_⟩, trivial⟩
    intro x mem
    simp only [List.map_cons, List.map_nil, makeRow, Row.claim, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact fixed_fits cfg.root
    · exact pathEnc_fits depth
    · exact framed
    · exact fixed_fits (cfg.hash _)

private theorem reserved_context (d : Domain) (k : Nat) (c : Bytes) :
    reserved (context d k c) = true := by
  rw [reserved, Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
  right
  rw [context, F, ← List.append_assoc]
  exact List.prefix_append ..

/-- **The publisher keeps the publication policy.** Take the signing log
of any run and the rows it had committed for one application at the end
of that run. Every history statement for that application that entered
XMSS names an index up to the final count and the commitment of the final
rows below it. The proof uses more: the index was the next free one when
the statement entered, and later rows never change earlier rows. The
conclusion keeps only the comparison with the final rows. -/
theorem on_chain (cfg : Config) (m : Signing.Material) (t : Signing.Trace)
    (cmds : List Command) (same : Signing.calls cfg.profile t = calls cfg initial cmds)
    (app : Bytes) :
    OnChain (Signing.honest cfg.profile m t) (cfg.domain app)
      (((run cfg initial cmds).book app).map Row.claim) := by
  rintro a k c M ⟨P, i, r, rfl, hr, hx, hM, signed⟩ bound
  have call := ((Signing.message_iff hr hx hM).mp signed).1
  rw [same] at call
  rcases calls_recorded (initial_valid cfg) trivial cmds _ call _ _ rfl with
    plain | ⟨other, j, le, cap, fx, _, eq⟩
  · rw [reserved_context] at plain
    exact Bool.noConfusion plain
  · have framed : Fits (context (cfg.domain other) j
        (head (cfg.domain other) (((run cfg initial cmds).book other).take j))) := by
      rw [← eq]
      exact fx
    obtain ⟨apps, rfl, rfl⟩ := context_inj bound
      (Nat.lt_of_lt_of_le cap cfg.profile.capacity_bound.2) hx framed eq
    have app_eq : other = app := apps.symm
    subst other
    rw [List.length_map]
    exact ⟨le, ((reachable cfg cmds).histories app).opening k⟩

/-! Every committed row has its entry. -/

/-- The entry into XMSS that a row records, read against the rows below
it: a bottom call at the row's address, under the context of its index
and their head, on a document with the row's digest. -/
def Row.Called (cfg : Config) (app : Bytes) (log : List Call) (below : List Row) (r : Row) :
    Prop :=
  ∃ m, (⟨r.address, some ⟨context (cfg.domain app) below.length
      (head (cfg.domain app) below), m⟩⟩ : Call) ∈ log ∧
    r.digest = Publisher.digest (cfg.domain app) below.length (head (cfg.domain app) below) m

/-- The call whose result a state holds before the write that follows it. -/
def inFlight (cfg : Config) (s : State) : List Call :=
  match s.phase with
  | .signed p job _ => [p.call (job.request cfg s.book)]
  | _ => []

/-- The log holds the entry of every committed row and of the call in flight. -/
structure Logged (cfg : Config) (log : List Call) (s : State) : Prop where
  rows : ∀ app k r, (s.book app)[k]? = some r → Row.Called cfg app log ((s.book app).take k) r
  flight : ∀ q ∈ inFlight cfg s, q ∈ log

private theorem Row.Called.later {cfg : Config} {app : Bytes} {log more : List Call}
    {below : List Row} {r : Row} (h : Row.Called cfg app log below r) :
    Row.Called cfg app (log ++ more) below r := by
  obtain ⟨m, mem, eq⟩ := h
  exact ⟨m, List.mem_append_left _ mem, eq⟩

/-- The state is unchanged. -/
private theorem Logged.stay {cfg : Config} {log more : List Call} {s : State}
    (h : Logged cfg log s) : Logged cfg (log ++ more) s :=
  ⟨fun app k r at_k => (h.rows app k r at_k).later,
    fun q mem => List.mem_append_left _ (h.flight q mem)⟩

/-- The rows are unchanged and no call is in flight. -/
private theorem Logged.quiet {cfg : Config} {log more : List Call} {s t : State}
    (h : Logged cfg log s) (same : t.book = s.book) (idle : inFlight cfg t = []) :
    Logged cfg (log ++ more) t := by
  refine ⟨fun app k r at_k => ?_, fun q mem => ?_⟩
  · rw [same] at at_k ⊢
    exact (h.rows app k r at_k).later
  · rw [idle] at mem
    cases mem

private theorem reserve_idle (cfg : Config) (book : Archive) (c : Branch) (job : Job)
    (w : Write) :
    (reserve cfg book c job w).1.book = book ∧ inFlight cfg (reserve cfg book c job w).1 = [] := by
  unfold reserve
  split
  · exact ⟨rfl, rfl⟩
  · cases w with
    | acknowledged => exact ⟨rfl, rfl⟩
    | uncertain persisted => cases persisted <;> exact ⟨rfl, rfl⟩

private theorem submit_idle (cfg : Config) (book : Archive) (c : Branch) (job : Job)
    (w : Write) :
    (submit cfg book c job w).1.book = book ∧ inFlight cfg (submit cfg book c job w).1 = [] := by
  unfold submit
  cases job with
  | plain r =>
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · exact reserve_idle ..
  | publish app k m =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · split
      · exact reserve_idle ..
      · exact ⟨rfl, rfl⟩

private theorem insert_called {cfg : Config} {log : List Call} {book : Archive} {app : Bytes}
    {row : Row}
    (rows : ∀ other k r, (book other)[k]? = some r →
      Row.Called cfg other log ((book other).take k) r)
    (new : Row.Called cfg app log (book app) row) :
    ∀ other k r, (insert book app row other)[k]? = some r →
      Row.Called cfg other log ((insert book app row other).take k) r := by
  intro other k r at_k
  by_cases eq : other = app
  · subst other
    simp only [insert, if_true] at at_k ⊢
    by_cases lt : k < (book app).length
    · rw [List.getElem?_append_left lt] at at_k
      rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
      exact rows app k r at_k
    · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at at_k
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at_k
      have last : k = (book app).length := by
        simp only [List.length_singleton] at inside
        omega
      subst k
      simp only [Nat.sub_self, List.getElem_cons_zero] at value
      subst r
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact new
  · simp only [insert, if_neg eq] at at_k ⊢
    exact rows other k r at_k

private theorem step_logged {cfg : Config} {log : List Call} {s : State} (valid : Valid cfg s)
    (h : Logged cfg log s) (cmd : Command) :
    Logged cfg (log ++ entered (step cfg s cmd).2) (step cfg s cmd).1 := by
  obtain ⟨book, ph⟩ := s
  cases cmd with
  | interrupt => cases ph <;> exact h.quiet rfl rfl
  | restart =>
    cases ph with
    | stopped c => exact h.quiet rfl rfl
    | _ => exact h.stay
  | read app k => cases ph <;> exact h.stay
  | deliver =>
    cases ph with
    | committed c app k =>
      simp only [step]
      split <;> exact h.quiet rfl rfl
    | _ => exact h.stay
  | submit job w =>
    cases ph with
    | ready c => exact h.quiet (submit_idle cfg book c job w).1 (submit_idle cfg book c job w).2
    | _ => exact h.stay
  | invoke record =>
    cases ph with
    | reserved p job =>
      exact ⟨fun app k r at_k => (h.rows app k r at_k).later,
        fun q mem => List.mem_append_right _ mem⟩
    | _ => exact h.stay
  | finish w =>
    cases ph with
    | signed p job record =>
      simp only [step, finish]
      split
      · rename_i bottom
        cases job with
        | plain r => exact h.quiet rfl rfl
        | publish app k m =>
          have call := h.flight _ (List.mem_singleton_self _)
          obtain ⟨_, next, _⟩ := valid.safe
          change k = (book app).length at next
          subst k
          have new : Row.Called cfg app log (book app)
              (makeRow (cfg.domain app) (book app) m p.address
                (cfg.profile.toByte :: (p.parents.flatten ++ record))) := by
            refine ⟨m, ?_, rfl⟩
            simpa only [Plan.call, bottom, if_true, Job.request] using call
          have grown := insert_called h.rows new
          simp only [commit]
          cases w with
          | acknowledged =>
            exact ⟨fun a k r at_k => (grown a k r at_k).later, fun q mem => by cases mem⟩
          | uncertain persisted =>
            cases persisted
            · exact h.quiet rfl rfl
            · exact ⟨fun a k r at_k => (grown a k r at_k).later, fun q mem => by cases mem⟩
      · cases w with
        | acknowledged => exact h.quiet rfl rfl
        | uncertain persisted => cases persisted <;> exact h.quiet rfl rfl
    | _ => exact h.stay

private theorem run_logged {cfg : Config} {log : List Call} {s : State} (valid : Valid cfg s)
    (h : Logged cfg log s) (cmds : List Command) :
    Logged cfg (log ++ calls cfg s cmds) (run cfg s cmds) := by
  induction cmds generalizing s log with
  | nil => simpa [calls, run] using h
  | cons cmd rest ih =>
    have next := ih (step_advances valid cmd).valid (step_logged valid h cmd)
    rw [List.append_assoc] at next
    exact next

/-- **Every committed row has its call.** In any run, each committed row
names the address and the document digest of one bottom call of that run,
made under the context of the row's index and the head of the rows below it. -/
theorem rows_called (cfg : Config) (cmds : List Command) (app : Bytes) {k : Nat} {r : Row}
    (row : ((run cfg initial cmds).book app)[k]? = some r) :
    Row.Called cfg app (calls cfg initial cmds) (((run cfg initial cmds).book app).take k) r := by
  have start : Logged cfg [] initial :=
    ⟨fun _ _ _ at_k => by simp [initial] at at_k, fun _ mem => by cases mem⟩
  have all := (run_logged (initial_valid cfg) start cmds).rows app k r row
  rwa [List.nil_append] at all

/-- **Every committed claim entered XMSS.** Take the signing log of any
run and the rows it had committed for one application at the end of that
run. Each row names the address and the document digest of an entry of
that log, under the context for the row's index and the commitment of the
rows below it. The digits of the address fit U32. This is the converse of
`on_chain`. It concerns the entry alone. A row's signature is the profile
byte, the parent certificates installed earlier and the bottom record the
caller supplied as the result of that call. No step checks those records. -/
theorem ledger_entered (cfg : Config) (m : Signing.Material) (t : Signing.Trace)
    (cmds : List Command) (same : Signing.calls cfg.profile t = calls cfg initial cmds)
    (app : Bytes) :
    LedgerEntered (Signing.honest cfg.profile m t) (cfg.domain app)
      (((run cfg initial cmds).book app).map Row.claim) := by
  intro k x at_k
  rw [List.getElem?_map] at at_k
  cases row : ((run cfg initial cmds).book app)[k]? with
  | none =>
    rw [row] at at_k
    cases at_k
  | some r =>
    rw [row] at at_k
    obtain rfl : r.claim = x := Option.some.inj at_k
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp row
    obtain ⟨M, call, digest_eq⟩ := rows_called cfg cmds app row
    have size : (((run cfg initial cmds).book app).take k).length = k := by
      rw [List.length_take]
      omega
    rw [size, ((reachable cfg cmds).histories app).opening k] at call digest_eq
    rw [← same] at call
    obtain ⟨P, i, eq⟩ := Signing.split_call call
    change r.address = P ++ [i] at eq
    obtain ⟨_, fx, fM⟩ := Signing.reserved_request call
    rw [eq] at call
    have pos := Signing.position call
    refine ⟨r.address, M, ?_, ?_, P, i, Signing.disclosure m P i, eq,
      Signing.disclosure_fits m P i, fx, fM, ?_⟩
    · rw [eq]
      intro j mem
      rcases List.mem_append.mp mem with path | last
      · exact Nat.lt_of_lt_of_le (pos.path j path) cfg.profile.width_le
      · obtain rfl := List.mem_singleton.mp last
        exact Nat.lt_of_lt_of_le pos.digit cfg.profile.width_le
    · rw [Row.claim, digest_eq]
    · exact (Signing.message_iff (Signing.disclosure_fits m P i) fx fM).mpr ⟨call, rfl⟩

end Cylor.Publisher
