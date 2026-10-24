import Colang.Types
import Colang.Concurrent
import Colang.Capture

/-!
One queued callback owns an aggregate and borrows a reader in its caller's
suspended stack. The token in the scheduler identifies the callback's storage.
A checked task consumes the token to invoke it; cancellation transfers an
uninvoked callback to cleanup. Both the body and the generated cleanup code
operate on the concrete value, including the discriminator of a sum.
-/
namespace Colang.Callback

open Colang.Types (Ty Value Expr Carries Meaning)
open Colang.Resource (Owner Receipt)
open Colang.Concurrent (World Event)

/-- Closed auto-disposable types have structural cleanup code. -/
inductive Drop where
  | trivial | handle | pair (a b : Drop) | sum (a b : Drop)
  deriving DecidableEq, Repr

def glue : Ty → Option Drop
  | .word => some .trivial
  | .handle .auto => some .handle
  | .handle .mustFinish | .param _ => none
  | .pair a b => do return .pair (← glue a) (← glue b)
  | .sum a b => do return .sum (← glue a) (← glue b)

def Drop.run : Drop → Value → Option (List Receipt)
  | .trivial, _ => some []
  | .handle, .word n => some [⟨n, .dispose⟩]
  | .pair a b, .pair x y => do return (← a.run x) ++ (← b.run y)
  | .sum a _, .left x => a.run x
  | .sum _ b, .right y => b.run y
  | _, _ => none

def disposed (o : Owner) : Receipt := ⟨o.id, .dispose⟩

theorem glue_correct (h : Carries ρ t v os) (code : glue t = some d) :
    d.run v = some (os.map disposed) ∧ ∀ o ∈ os, o.policy = .auto := by
  induction h generalizing d with
  | word => cases code; simp [Drop.run]
  | handle =>
    rename_i p i
    cases p <;> simp [glue] at code
    subst d
    simp [Drop.run, disposed]
  | param _ => contradiction
  | pair ha hb ia ib =>
    rename_i a x xs b y ys
    cases ga : glue a <;> cases gb : glue b <;> simp [glue, ga, gb] at code
    subst d
    obtain ⟨la, aa⟩ := ia ga
    obtain ⟨lb, ab⟩ := ib gb
    exact ⟨by simp [Drop.run, la, lb], fun o member => (List.mem_append.mp member).elim (aa o) (ab o)⟩
  | left h ih =>
    rename_i a x os b
    cases ga : glue a <;> cases gb : glue b <;> simp [glue, ga, gb] at code
    subst d
    exact ih ga
  | right h ih =>
    rename_i b x os a
    cases ga : glue a <;> cases gb : glue b <;> simp [glue, ga, gb] at code
    subst d
    exact ih gb

structure Code where
  body : Expr Unit
  envDrop : Drop
  resultDrop : Drop

def compile (a : Ty) (f : Expr Ty) : Option Code := do
  let b ← f.infer (.pair .word a)
  return ⟨f.erase, ← glue a, ← glue b⟩

inductive Action where
  | idle | invoke | dispose
  deriving DecidableEq

/-- A release instruction held by a task is the callback invocation. Retirement
    of a mailbox or task bypasses invocation and eventually calls its destructor. -/
def action (w : World Unit) : Event Unit → Action
  | .run a =>
    match w.program a with
    | some (.release _ :: _) => if () ∈ w.bags (.task a) then .invoke else .idle
    | _ => .idle
  | .completeCleanup _ => if () ∈ w.bags .cleanup then .dispose else .idle
  | _ => .idle

structure State where
  workers : World Unit
  cell : Option (Value × Drop)
  calls : Nat := 0
  receipts : List Receipt := []

/-- One load through the captured reader runs at invocation time, while the
    parent stack is suspended. Only the resulting scalar reaches the value code. -/
def step (c : Code) (h : Capture.Heap) (reader : Capture.Value) (s : State) (e : Event Unit) :
    Option State := do
  let w ← (Concurrent.tick s.workers e).toOption
  match action s.workers e with
  | .idle => return {s with workers := w}
  | .invoke =>
    let (env, _) ← s.cell
    let .num n ← (reader.call h).toOption | none
    let v ← c.body.run (.pair (.word n) env)
    return {s with workers := w, cell := some (v, c.resultDrop), calls := s.calls + 1}
  | .dispose =>
    let (v, d) ← s.cell
    let log ← d.run v
    return {s with workers := w, cell := none, receipts := log ++ s.receipts}

def run (c : Code) (h : Capture.Heap) (reader : Capture.Value) (s : State) :
    List (Event Unit) → Option State
  | [] => some s
  | e :: es => do run c h reader (← step c h reader s e) es

/-- The operational completion condition is membership in the scheduler's
    terminal bag. Partial schedules can leave the callback queued or pending. -/
inductive Phase (ρ : Meaning) (a b : Ty) (c : Code) (original : List Owner) (s : State) : Prop where
  | fresh (v : Value) :
    s.cell = some (v, c.envDrop) → Carries ρ a v original → s.calls = 0 → s.receipts = [] →
    () ∉ s.workers.bags .finished → Phase ρ a b c original s
  | invoked (v : Value) (owned : List Owner) :
    s.cell = some (v, c.resultDrop) → Carries ρ b v owned → owned.Perm original →
    s.calls = 1 → s.receipts = [] → () ∈ s.workers.bags .cleanup → Phase ρ a b c original s
  | drained : s.cell = none → s.calls ≤ 1 → s.receipts.Perm (original.map disposed) →
    () ∈ s.workers.bags .finished → Phase ρ a b c original s

private theorem dispose_iff (w : World Unit) (e : Event Unit) :
    action w e = .dispose ↔ e = .completeCleanup () ∧ () ∈ w.bags .cleanup := by
  cases e with
  | run a =>
    simp only [action]
    split <;> (repeat' split) <;> simp
  | cancelTask | closeMailbox => simp [action]
  | completeCleanup _ => by_cases mem : () ∈ w.bags .cleanup <;> simp [action, mem]

theorem invoke_origin {w w' : World Unit} {e : Event Unit} (call : action w e = .invoke)
    (tick : Concurrent.tick w e = .ok w') :
    (∃ a, () ∈ w.bags (.task a)) ∧ () ∈ w'.bags .cleanup := by
  cases e with
  | run a =>
    cases pc : w.program a with
    | none => simp [action, pc] at call
    | some body =>
      cases body with
      | nil => simp [action, pc] at call
      | cons op rest =>
        cases op with
        | send | receive => simp [action, pc] at call
        | release token =>
          cases token
          by_cases held : () ∈ w.bags (.task a)
          · simp only [Concurrent.tick, pc, if_pos held] at tick
            cases tick
            exact ⟨⟨a, held⟩, List.mem_cons_self ..⟩
          · simp [action, pc, held] at call
  | cancelTask | closeMailbox => contradiction
  | completeCleanup _ => simp only [action] at call; split at call <;> contradiction

private theorem reader_sound (h : Capture.Heap) (typed : Capture.Fits h.size r (.thunk env .num)) :
    ∃ n, r.call h = .ok (.num n) := by
  obtain ⟨v, executed, value⟩ := Capture.check_sound (.force .input) h typed (by rfl : _ = some .num)
  cases value
  exact ⟨_, executed⟩

theorem tick_ok (valid : Concurrent.Valid (fun _ : Unit => true) w) (e : Event Unit) :
    ∃ w', Concurrent.tick w e = .ok w' ∧ Concurrent.Valid (fun _ : Unit => true) w' := by
  obtain ⟨w', ran, hw'⟩ := Concurrent.all_schedules valid [e]
  cases ht : Concurrent.tick w e with
  | error _ => simp [Concurrent.run, ht, Except.bind] at ran
  | ok t =>
    have eq : t = w' := by simpa [Concurrent.run, ht, Except.bind] using ran
    exact ⟨w', eq ▸ rfl, hw'⟩

private theorem step_sound {f : Expr Ty} (infer : f.infer (.pair .word a) = some b)
    (c : Code) (body : c.body = f.erase) (input : glue a = some c.envDrop)
    (output : glue b = some c.resultDrop) (readOK : Capture.Fits h.size reader (.thunk env .num))
    (hw : Concurrent.Valid (fun _ : Unit => true) s.workers) (phase : Phase ρ a b c orig s)
    (e : Event Unit) :
    ∃ next, step c h reader s e = some next ∧
      Concurrent.Valid (fun _ : Unit => true) next.workers ∧ Phase ρ a b c orig next := by
  obtain ⟨w, tick, ok⟩ := tick_ok hw e
  cases act : action s.workers e with
  | idle =>
    let next := {s with workers := w}
    refine ⟨next, by simp [step, tick, act, next, Except.toOption], ok, ?_⟩
    have quiet : ¬(e = .completeCleanup () ∧ () ∈ s.workers.bags .cleanup) := by
      intro due
      have := (dispose_iff ..).mpr due
      simp_all
    have same := (Concurrent.finished_iff (r := ()) tick).trans (or_iff_left quiet)
    cases phase with
    | fresh v cell has fresh empty active =>
      exact .fresh v cell has fresh empty (fun m => active (same.mp m))
    | invoked v os cell has perm called empty pending =>
      have still := Concurrent.terminal_stays_terminal (.inl pending) tick
      have noFinish : () ∉ s.workers.bags .finished := by
        intro hit
        have := Concurrent.exclusive hw pending hit
        contradiction
      exact .invoked v os cell has perm called empty (still.resolve_right (fun m => noFinish (same.mp m)))
    | drained none calls receipts terminal =>
      exact .drained none calls receipts (same.mpr terminal)
  | invoke =>
    obtain ⟨⟨task, held⟩, pending⟩ := invoke_origin act tick
    cases phase with
    | fresh v cell has calls receipts active =>
      obtain ⟨n, got⟩ := reader_sound _ readOK
      obtain ⟨y, owned, ran, fits, perm⟩ := Types.infer_sound f (.pair (Carries.word (n := n)) has) infer
      let next := {s with workers := w, cell := some (y, c.resultDrop), calls := s.calls + 1}
      refine ⟨next, ?_, ok, .invoked y owned rfl fits perm (by simp [next, calls]) receipts pending⟩
      simp [step, tick, act, cell, got, body, Types.erase_run, ran, next, Except.toOption]
    | invoked _ _ _ _ _ _ _ moved =>
      have := Concurrent.exclusive hw held moved
      contradiction
    | drained _ _ _ moved =>
      have := Concurrent.exclusive hw held moved
      contradiction
  | dispose =>
    have due := (dispose_iff ..).mp act
    have terminal := (Concurrent.finished_iff tick).mpr (.inr due)
    cases phase with
    | fresh v cell has calls receipts active =>
      have drop := (glue_correct has input).1
      let next := {s with workers := w, cell := none, receipts := orig.map disposed ++ s.receipts}
      refine ⟨next, by simp [step, tick, act, cell, drop, next, Except.toOption], ok, ?_⟩
      exact .drained rfl (by simp [next, calls]) (by simp [next, receipts]) terminal
    | invoked v owned cell has perm calls receipts pending =>
      have drop := (glue_correct has output).1
      let next := {s with workers := w, cell := none, receipts := owned.map disposed ++ s.receipts}
      refine ⟨next, by simp [step, tick, act, cell, drop, next, Except.toOption], ok, ?_⟩
      exact .drained rfl (by simp [next, calls]) (by simpa [next, receipts] using perm.map disposed) terminal
    | drained _ _ _ done =>
      have := Concurrent.exclusive hw due.2 done
      contradiction

private theorem run_safe {f : Expr Ty} (infer : f.infer (.pair .word a) = some b)
    (c : Code) (body : c.body = f.erase) (input : glue a = some c.envDrop)
    (output : glue b = some c.resultDrop) (readOK : Capture.Fits h.size reader (.thunk env .num))
    (hw : Concurrent.Valid (fun _ : Unit => true) s.workers) (phase : Phase ρ a b c orig s)
    (schedule : List (Event Unit)) :
    ∃ final, run c h reader s schedule = some final ∧
      Concurrent.Valid (fun _ : Unit => true) final.workers ∧ Phase ρ a b c orig final := by
  induction schedule generalizing s with
  | nil => exact ⟨s, rfl, hw, phase⟩
  | cons e es ih =>
    obtain ⟨mid, one, checked, tracking⟩ := step_sound infer c body input output readOK hw phase e
    obtain ⟨final, rest, safe⟩ := ih checked tracking
    exact ⟨final, by simp [run, one, rest], safe⟩

def initial (workers : World Unit) (c : Code) (v : Value) : State :=
  ⟨workers, some (v, c.envDrop), 0, []⟩

/-- While the token is live, the actual cell contains all owners. When the
    scheduler reports completion, its observed receipts account for all of them.
    With distinct incoming IDs this is one receipt per physical resource. -/
structure Accounted (ρ : Meaning) (orig : List Owner) (s : State) : Prop where
  calls : s.calls ≤ 1
  pending : () ∉ s.workers.bags .finished → s.receipts = [] ∧
    ∃ v d t owned, s.cell = some (v, d) ∧ Carries ρ t v owned ∧ owned.Perm orig
  settled : () ∈ s.workers.bags .finished →
    s.cell = none ∧ s.receipts.Perm (orig.map disposed)

private theorem Phase.accounted (p : Phase ρ a b c orig s)
    (valid : Concurrent.Valid (fun _ : Unit => true) s.workers) : Accounted ρ orig s := by
  cases p with
  | fresh v cell has zero log active =>
    exact ⟨by omega, fun _ => ⟨log, v, _, _, orig, cell, has, .rfl⟩,
      fun ended => False.elim (active ended)⟩
  | invoked v owned cell has perm one log pending =>
    refine ⟨by omega, fun _ => ⟨log, v, _, _, owned, cell, has, perm⟩, ?_⟩
    intro ended
    have := Concurrent.exclusive valid pending ended
    contradiction
  | drained empty calls log done =>
    exact ⟨calls, fun h => False.elim (h done), fun _ => ⟨empty, log⟩⟩

/-- Closure creation, borrowing, body typing, scheduler custody, and emitted
    cleanup are checked together for any legal program and any finite schedule. -/
theorem checked_schedule (producer : Capture.Expr) (heap : Capture.Heap)
    (input : Capture.Fits heap.size x t)
    (borrow : producer.check heap.size t = some (.thunk captured .num))
    (body : Expr Ty) (built : compile a body = some c) (owns : Carries ρ a v orig)
    (world : Concurrent.Valid (fun _ : Unit => true) w) (unspent : () ∉ w.bags .finished)
    (events : List (Event Unit)) :
    ∃ reader final, producer.eval heap x = .ok reader ∧
      run c heap reader (initial w c v) events = some final ∧
      Concurrent.Valid (fun _ : Unit => true) final.workers ∧ Accounted ρ orig final := by
  obtain ⟨r, hr, tr⟩ := Capture.check_sound producer heap input borrow
  cases hb : body.infer (.pair .word a) with
  | none => simp [compile, hb] at built
  | some b =>
    cases gi : glue a <;> cases go : glue b <;> simp [compile, hb, gi, go] at built
    rename_i dropIn dropOut
    subst c
    let c : Code := ⟨body.erase, dropIn, dropOut⟩
    obtain ⟨final, execution, hw, phase⟩ := run_safe hb c rfl gi go tr world
      (Phase.fresh v (s := initial w c v) rfl owns rfl rfl unspent) events
    exact ⟨r, final, hr, execution, hw, phase.accounted hw⟩

private theorem step_observations {s next : State} (ran : step c h reader s e = some next) :
    Concurrent.tick s.workers e = .ok next.workers ∧
    next.calls = s.calls + if action s.workers e = .invoke then 1 else 0 := by
  cases tick : Concurrent.tick s.workers e with
  | error _ => simp [step, tick, Except.toOption] at ran
  | ok w =>
    cases act : action s.workers e with
    | idle => simp [step, tick, act, Except.toOption] at ran; subst next; simp [act]
    | invoke =>
      cases cell : s.cell with
      | none => simp [step, tick, act, cell, Except.toOption] at ran
      | some pair =>
        cases rr : reader.call h with
        | error _ => simp [step, tick, act, cell, rr, Except.toOption] at ran
        | ok scalar =>
          cases scalar <;> simp [step, tick, act, cell, rr, Except.toOption] at ran
          rename_i n
          cases out : c.body.run (.pair (.word n) pair.1) <;> simp [out] at ran
          subst next
          simp
    | dispose =>
      cases cell : s.cell with
      | none => simp [step, tick, act, cell, Except.toOption] at ran
      | some pair =>
        cases log : pair.2.run pair.1 <;> simp [step, tick, act, cell, log, Except.toOption] at ran
        subst next
        simp

private def BeforeCall (s : State) : Prop :=
  (∀ q, s.workers.mailboxOpen q = true) ∧
  (s.calls = 0 → () ∉ s.workers.bags .cleanup ∧ () ∉ s.workers.bags .finished)

private theorem ordinary_step {s next : State} (before : BeforeCall s) (ord : Concurrent.Ordinary e)
    (ran : step c h reader s e = some next) : BeforeCall next := by
  obtain ⟨tick, count⟩ := step_observations ran
  obtain ⟨opened, enqueued⟩ := Concurrent.ordinary_cleanup before.1 ord tick
  refine ⟨opened, ?_⟩
  intro zero
  have prior : s.calls = 0 := by omega
  have idle : action s.workers e ≠ .invoke := by intro call; simp [call, zero] at count
  obtain ⟨noCleanup, noReceipt⟩ := before.2 prior
  constructor
  · intro held
    rcases enqueued () held with old | ⟨a, rest, rfl, pc, has⟩
    · exact noCleanup old
    · exact idle (by simp [action, pc, has])
  · intro finished
    rcases (Concurrent.finished_iff tick).mp finished with old | ⟨_, pending⟩
    · exact noReceipt old
    · exact noCleanup pending

private theorem ordinary_run {s final : State} (before : BeforeCall s)
    (schedule : List (Event Unit)) (ord : ∀ e ∈ schedule, Concurrent.Ordinary e)
    (ran : run c h reader s schedule = some final) : BeforeCall final := by
  induction schedule generalizing s with
  | nil => simp [run] at ran; simpa [← ran] using before
  | cons e es ih =>
    cases one : step c h reader s e with
    | none => simp [run, one] at ran
    | some mid =>
      apply ih (ordinary_step before (ord e (by simp)) one) (fun k member => ord k (by simp [member]))
      simpa [run, one] using ran

/-- An uncancelled group that reached its terminal receipt invoked the callback
    exactly once. A group with a closed mailbox or cancellation can dispose it
    without invoking it. This also permits schedules that never make progress. -/
theorem normal_completion {final : State} (ok : Accounted ρ orig final)
    (opened : ∀ q, w.mailboxOpen q = true) (fresh : () ∉ w.bags .cleanup ∧ () ∉ w.bags .finished)
    (es : List (Event Unit)) (normal : ∀ e ∈ es, Concurrent.Ordinary e)
    (ran : run c h reader (initial w c v) es = some final) (settled : () ∈ final.workers.bags .finished) :
    final.calls = 1 := by
  have before := ordinary_run (s := initial w c v) ⟨opened, fun _ => fresh⟩ es normal ran
  have pos : final.calls ≠ 0 := fun zero => (before.2 zero).2 settled
  have := ok.calls
  omega

namespace Examples

private def environment : Ty := .pair (.handle .auto) (.sum .word (.handle .auto))
private def payload : Value := .pair (.word 13) (.right (.word 77))
private def body : Expr Ty := .op .swap
private def borrowed : Capture.Expr := .thunk .input [.load]
private def reader : Capture.Value := .closure (.addr 0) [.load]
private def heap : Capture.Heap := #[41]
private def world := Concurrent.Example.handoff
private def received : List (Event Unit) := [.run 0, .run 1, .run 1]

private def execute (ty : Ty) (f : Expr Ty) (env : Value) (events : List (Event Unit))
    (stack : Capture.Heap := heap) : Option State := do
  let c ← compile ty f
  run c stack reader (initial world c env) events

private def observe (s : State) := (s.calls, s.cell.map Prod.fst, s.receipts)

example : Carries (fun _ _ => none) environment payload [⟨13, .auto⟩, ⟨77, .auto⟩] :=
  .pair .handle (.right .handle)
example : borrowed.check 1 (.ref 0) = some (.thunk (.ref 0) .num) ∧
    borrowed.eval heap (.addr 0) = .ok reader := ⟨rfl, rfl⟩

-- The queued callback reads the parent's cell and moves both owners to its
-- output. Repeated scheduler and completion notifications produce one receipt each.
example : (execute environment body payload received).map observe =
    some (1, some (.pair payload (.word 41)), []) := rfl
example : (execute environment body payload (received ++ [.run 1, .completeCleanup (), .completeCleanup ()])).map observe =
    some (1, none, [⟨13, .dispose⟩, ⟨77, .dispose⟩]) := rfl

-- Mailbox retirement after enqueue skips the body. Disposing this alternate
-- capture with identical word bits releases only the active owner.
example : (execute environment body payload [.run 0, .closeMailbox 5, .completeCleanup ()]).map observe =
    some (0, none, [⟨13, .dispose⟩, ⟨77, .dispose⟩]) := rfl
example : (execute environment body (.pair (.word 13) (.left (.word 77)))
    [.run 0, .closeMailbox 5, .completeCleanup ()]).map observe =
    some (0, none, [⟨13, .dispose⟩]) := rfl

-- An unchecked escape lets the caller pop its stack before a queued read. The
-- very same accepted value transformation then fails before it can run.
private def escape := Capture.Expr.cell 41 (.thunk (.apply .first .input) [.load])
example : escape.check 0 .num = none ∧ escape.eval #[] (.num 0) = .ok reader := ⟨rfl, rfl⟩
example : (execute environment body payload received #[]).isNone := rfl

-- Attempting to invoke the same once-callback twice is distinct from a body
-- that duplicates a captured owner. The second task instruction is stale.
private def callAgain : List (Concurrent.Op Unit) := [.receive 5 (), .release (), .release ()]
example : Concurrent.accepts [] callAgain = false := rfl
private def repeatWorker : World Unit :=
  {world with program := fun id => if id = 1 then some callAgain else world.program id}
private def retried : Option State := do
  let c ← compile environment body
  run c heap reader (initial repeatWorker c payload) (received ++ [.run 1])
example : retried.isNone := rfl

-- A bad body can duplicate the owner's machine word. Feeding it to the raw
-- scheduler actually runs the destructor twice on resource 13.
private def double : Expr Ty := .thenDo (.op .second) (.op .copy)
private def twice : Code := ⟨double.erase, .handle, .pair .handle .handle⟩
example : (compile (.handle .auto) double).isNone := rfl
example : (run twice heap reader (initial world twice (.word 13))
    (received ++ [.completeCleanup ()])).map State.receipts =
    some [⟨13, .dispose⟩, ⟨13, .dispose⟩] := rfl

-- The error branch keeps only the error code and drops its live handle.
private def forgetOnError : Expr Ty := .thenDo (.op .second)
  (.casesOnSum (.op .keep) (.op .second))
private def fallible : Ty := .sum .word (.pair (.handle .auto) .word)
private def forget : Code := ⟨forgetOnError.erase, .sum .trivial (.pair .handle .trivial), .trivial⟩
example : (compile fallible forgetOnError).isNone := rfl
example : (run forget heap reader (initial world forget (.right (.pair (.word 13) (.word 4))))
    (received ++ [.completeCleanup ()])).map observe = some (1, none, []) := rfl

end Examples
end Colang.Callback
