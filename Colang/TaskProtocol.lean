import Colang.Callback
import Colang.Interface
import Colang.Transfer

/-!
A single transferable obligation follows the existing task/mailbox scheduler.
Its normal terminal program and its cancellation handler use a library's
protocol. Execution can be cancelled between any two library operations. A
missing external response leaves the reaper holding the uncompleted obligation.
-/
namespace Colang.TaskProtocol

open Interface (Spec Implements Code)
open Concurrent (World Event)

/-- The handler is attached to the residual program selected by the preceding
    result. The runtime retains executable continuations, not abstract states. -/
inductive Job (Op R : Type) where
  | ret (result : R) (cleanup : Code Op R)
  | call (op : Op) (yes no : Job Op R) (cleanup : Code Op R)

def Job.cleanup : Job Op R → Code Op R
  | .ret _ f | .call _ _ _ f => f

def protect (api : Spec S Op R) (cleanup : S → Code Op R) (s : S) : Code Op R → Job Op R
  | .ret r => .ret r (cleanup s)
  | .call op l r =>
    let after := fun b => ((api.rule s op).bind fun o => o.after b).getD s
    .call op (protect api cleanup (after true) l) (protect api cleanup (after false) r) (cleanup s)

private def branches (rule : Option (Interface.Outcomes S)) (yes no : S → Bool) : Bool :=
  match rule with
  | none => false
  | some (.only true t) => yes t
  | some (.only false t) => no t
  | some (.both y n) => yes y && no n

/-- Both normal execution and cancellation at each reachable program point
    must satisfy the library specification. -/
def Job.check (api : Spec S Op R) (s : S) : Job Op R → Bool
  | .ret r f => Interface.check api s f && api.finish s r
  | .call op y n f => Interface.check api s f &&
    branches (api.rule s op) (fun t => y.check api t) (fun t => n.check api t)

inductive Cursor (Op R : Type) where
  | worker (p : Job Op R)
  | reaper (p : Code Op R)

def Cursor.recover : Cursor Op R → Cursor Op R
  | .worker p => .reaper p.cleanup
  | .reaper p => .reaper p

def Cursor.check (api : Spec S Op R) (s : S) : Cursor Op R → Bool
  | .worker p => p.check api s
  | .reaper p => Interface.check api s p

private theorem recover_ok (p : Cursor Op R) (ok : p.check api s = true) :
    p.recover.check api s = true := by
  cases p with
  | reaper => exact ok
  | worker p => cases p <;> exact (Bool.and_eq_true_iff.mp ok).1

inductive Head (Op R : Type) where
  | ret (r : R)
  | call (op : Op) (yes no : Cursor Op R)

def Cursor.head : Cursor Op R → Head Op R
  | .worker (.ret r _) | .reaper (.ret r) => .ret r
  | .worker (.call op l r _) => .call op (.worker l) (.worker r)
  | .reaper (.call op l r) => .call op (.reaper l) (.reaper r)

private def Head.check (api : Spec S Op R) (s : S) : Head Op R → Bool
  | .ret r => api.finish s r
  | .call op y n => branches (api.rule s op) (fun t => y.check api t) (fun t => n.check api t)

private theorem head_ok (p : Cursor Op R) (ok : p.check api s = true) :
    p.head.check api s = true := by
  cases p with
  | worker p => cases p <;> exact (Bool.and_eq_true_iff.mp ok).2
  | reaper p =>
    cases p with
    | ret => exact ok
    | call op y n =>
      cases h : api.rule s op with
      | none => simp [Cursor.check, Interface.check, h] at ok
      | some v =>
        cases v with
        | only b t => cases b <;> simpa [Cursor.head, Head.check, Cursor.check, Interface.check,
            branches, h] using ok
        | both => simpa [Cursor.head, Head.check, Cursor.check, Interface.check, branches, h] using ok

inductive Advance (Op R X : Type) where
  | more (p : Cursor Op R) (x : X)
  | done (r : R)

/-- An operation without a response waits without affecting the external state.
    Each response includes all observable effects of that particular operation. -/
def advance (invoke : Op → X → E → Option (Bool × X)) (p : Cursor Op R) (x : X)
    (response : Option E) : Option (Advance Op R X) :=
  match p.head with
  | .ret r => some (.done r)
  | .call op l r =>
    match response with
    | none => some (.more p x)
    | some e => do
      let (b, x') ← invoke op x e
      return .more (if b then l else r) x'

private def Advance.good (api : Spec S Op R) (rep : S → X → Prop) (post : R → X → Prop)
    (start : X) : Advance Op R X → Prop
  | .done r => post r start
  | .more p x => ∃ q, rep q x ∧ p.check api q = true

section

variable {S Op R X E : Type} {api : Spec S Op R} {invoke : Op → X → E → Option (Bool × X)}
  {rep : S → X → Prop} {post : R → X → Prop}

private theorem advance_sound (lib : Implements api invoke rep post) (p : Cursor Op R)
    (entry : rep q x) (typed : p.check api q = true) (input : Option E) :
    ∃ out, advance invoke p x input = some out ∧ out.good api rep post x := by
  have ready := head_ok p typed
  cases top : p.head with
  | ret r =>
    exact ⟨.done r, by simp [advance, top], lib.exit _ _ _ entry (by simpa [top, Head.check] using ready)⟩
  | call op y n =>
    cases input with
    | none => exact ⟨.more p x, by simp [advance, top], q, entry, typed⟩
    | some e =>
      cases rule : api.rule q op with
      | none => simp [top, Head.check, branches, rule] at ready
      | some o =>
        obtain ⟨b, x', t, effect, after, repr⟩ := lib.step q op o x e entry rule
        refine ⟨.more (if b then y else n) x', by simp [advance, top, effect], t, repr, ?_⟩
        cases o with
        | only v s =>
          cases b <;> cases v <;> simp [Interface.Outcomes.after] at after <;>
            subst t <;> simpa [top, Head.check, branches, rule] using ready
        | both ys ns =>
          simp [top, Head.check, branches, rule] at ready
          cases b <;> simp [Interface.Outcomes.after] at after <;> subst t
          · exact ready.2
          · exact ready.1

structure State (Op R X : Type) where
  workers : World Unit
  cursor : Cursor Op R
  external : X
  receipts : List R := []

/-- Only a protocol return can publish completion. A worker first executes
    its release instruction, then publishes atomically. A reaper already
    has custody and executes just the completion tick. -/
private def publish (w : World Unit) (e : Event Unit) (actor : Callback.Action) :
    Option (World Unit) := do
  let next ← (Concurrent.tick w e).toOption
  if actor = .invoke then (Concurrent.tick next (.completeCleanup ())).toOption else some next

def step (invoke : Op → X → E → Option (Bool × X)) (s : State Op R X)
    (e : Event Unit) (response : Option E) : Option (State Op R X) := do
  let actor := Callback.action s.workers e
  if actor = .idle then
    let w ← (Concurrent.tick s.workers e).toOption
    return {s with workers := w}
  else
    let cursor := if actor = .dispose then s.cursor.recover else s.cursor
    match ← advance invoke cursor s.external response with
    | .more p x => return {s with cursor := p, external := x}
    | .done r =>
      let w ← publish s.workers e actor
      return {s with workers := w, receipts := r :: s.receipts}

def run (invoke : Op → X → E → Option (Bool × X)) (s : State Op R X) :
    List (Event Unit × Option E) → Option (State Op R X)
  | [] => some s
  | (e, response) :: rest => do run invoke (← step invoke s e response) rest

abbrev Custody (w : World Unit) := Concurrent.Valid (fun _ : Unit => true) w

inductive Valid (api : Spec S Op R) (rep : S → X → Prop) (post : R → X → Prop)
    (s : State Op R X) : Prop where
  | active (q : S) : rep q s.external → s.cursor.check api q = true →
      s.receipts = [] → () ∉ s.workers.bags .finished → Valid api rep post s
  | done (r : R) : post r s.external → s.receipts = [r] →
      () ∈ s.workers.bags .finished → Valid api rep post s

private theorem publication (hw : Custody w) (work : Callback.action w e ≠ .idle) :
    ∃ u, publish w e (Callback.action w e) = some u ∧ Custody u ∧
      () ∈ u.bags .finished ∧ () ∉ w.bags .finished := by
  obtain ⟨w', tick, valid⟩ := Callback.tick_ok hw e
  cases kind : Callback.action w e with
  | idle => contradiction
  | invoke =>
    obtain ⟨⟨a, held⟩, pending⟩ := Callback.invoke_origin kind tick
    obtain ⟨u, receipt, good⟩ := Callback.tick_ok valid (.completeCleanup ())
    refine ⟨u, by simp [publish, tick, receipt, Except.toOption], good,
      (Concurrent.finished_iff receipt).mpr (.inr ⟨rfl, pending⟩), ?_⟩
    intro closed
    have := Concurrent.exclusive hw held closed
    contradiction
  | dispose =>
    have due := (Callback.dispose_iff w e).mp kind
    refine ⟨w', by simp [publish, tick, Except.toOption], valid,
      (Concurrent.finished_iff tick).mpr (.inr due), ?_⟩
    intro closed
    have := Concurrent.exclusive hw due.2 closed
    contradiction

private theorem step_sound (lib : Implements api invoke rep post) (hw : Custody s.workers)
    (valid : Valid api rep post s) (e : Event Unit) (response : Option E) :
    ∃ t, step invoke s e response = some t ∧ Custody t.workers ∧ Valid api rep post t := by
  by_cases idle : Callback.action s.workers e = .idle
  · obtain ⟨w, tick, good⟩ := Callback.tick_ok hw e
    let t := {s with workers := w}
    refine ⟨t, by simp [step, idle, tick, Except.toOption, t], good, ?_⟩
    have quiet : ¬(e = .completeCleanup () ∧ () ∈ s.workers.bags .cleanup) := by
      intro due
      have := (Callback.dispose_iff _ _).mpr due
      simp_all
    have same := (Concurrent.finished_iff (r := ()) tick).trans (or_iff_left quiet)
    cases valid with
    | active q entry typed log live => exact .active q entry typed log (fun m => live (same.mp m))
    | done r settled log complete => exact .done r settled log (same.mpr complete)
  · obtain ⟨u, emit, held, receipt, fresh⟩ := publication hw idle
    cases valid with
    | done r settled log complete => contradiction
    | active q entry typed log live =>
      let p := if Callback.action s.workers e = .dispose then s.cursor.recover else s.cursor
      have allowed : p.check api q = true := by
        unfold p
        split
        · exact recover_ok _ typed
        · exact typed
      obtain ⟨out, transition, safe⟩ := advance_sound lib p entry allowed response
      dsimp only [p] at transition
      cases out with
      | more cursor x =>
        obtain ⟨q', repr, ready⟩ := safe
        let t := {s with cursor := cursor, external := x}
        exact ⟨t, by simp [step, idle, transition, t], hw, .active q' repr ready log live⟩
      | done r =>
        let t := {s with workers := u, receipts := r :: s.receipts}
        exact ⟨t, by simp [step, idle, transition, emit, t], held,
          .done r safe (by simp [t, log]) receipt⟩

/-- Every finite schedule starting with a checked protocol and valid custody
    preserves both invariants. This includes cancellation between the external
    application and the operation that reconciles its unknown outcome. -/
theorem all_schedules (lib : Implements api invoke rep post) (hw : Custody s.workers)
    (valid : Valid api rep post s) (schedule : List (Event Unit × Option E)) :
    ∃ t, run invoke s schedule = some t ∧ Custody t.workers ∧ Valid api rep post t := by
  induction schedule generalizing s with
  | nil => exact ⟨s, rfl, hw, valid⟩
  | cons e rest ih =>
    obtain ⟨mid, stepOK, held, ready⟩ := step_sound lib hw valid e.1 e.2
    obtain ⟨t, ran, good, final⟩ := ih held ready
    exact ⟨t, by simp [run, stepOK, ran], good, final⟩

theorem completed (valid : Valid api rep post s) (done : () ∈ s.workers.bags .finished) :
    ∃ r, s.receipts = [r] ∧ post r s.external := by
  cases valid with
  | active => contradiction
  | done r settled log _ => exact ⟨r, log, settled⟩

theorem pending (hw : Custody s.workers) (valid : Valid api rep post s)
    (waiting : () ∈ s.workers.bags .cleanup) : s.receipts = [] := by
  cases valid with
  | active _ _ _ log _ => exact log
  | done _ _ _ receipt =>
    have := Concurrent.exclusive hw waiting receipt
    contradiction

end

namespace Transaction

open Interface.Settlement (Phase Action Outcome Network api invoke rep post settle abandon blindRetry)
open Resource (Machine Owner Receipt Terminal Accounted)

def reconcile : Code Action Outcome := .call .reconcile (.ret .applied) abandon

def recovery : Phase → Code Action Outcome
  | .fresh => abandon
  | .uncertain => reconcile
  | .committed => .ret .applied
  | .abandoned => .ret .unapplied

structure Group where
  frame : Machine
  id : Nat
  process : State Action Outcome Nat

/-- The single Unit token in this task group denotes the detached owner ID.
    The counter supplied at entry models this transaction instance. No other
    external transaction or identifier is accessible to this group. -/
def Partition (g : Group) : Prop :=
  (g.id :: (Resource.liveIds g.frame.slots ++ g.frame.receipts.map Receipt.id)).Perm
    (List.range g.frame.nextId)

def accepts (slots : Resource.Shape) (i : Nat) (q : Phase) (body : Code Action Outcome) : Bool :=
  slots[i]? == some (some .mustFinish) && (protect api recovery q body).check api q

def execute (m : Machine) (i : Nat) (q : Phase) (x : Nat) (body : Code Action Outcome)
    (events : List (Event Unit × Option Network)) : Option Group := do
  let (slots, [id]) ← Transfer.detach [i] m.slots | none
  let initial : State Action Outcome Nat :=
    ⟨Concurrent.Example.handoff, .worker (protect api recovery q body), x, []⟩
  return ⟨{m with slots := slots}, id, ← run invoke initial events⟩

/-- The parent's owner is removed by Transfer.detach. Every task, queued
    message, pending reaper, or finished receipt refers to precisely this ID. -/
theorem checked_transfer (m : Machine) (i : Nat) (q : Phase) (x : Nat) (body : Code Action Outcome)
    (events : List (Event Unit × Option Network)) (parent : Accounted m)
    (typed : accepts (Resource.shape m.slots) i q body = true) (state : rep q x) :
    ∃ g, execute m i q x body events = some g ∧ Partition g ∧ Custody g.process.workers ∧
      Valid api rep post g.process ∧ m.slots[i]? = some (some ⟨g.id, .mustFinish⟩) := by
  obtain ⟨slot, program⟩ := Bool.and_eq_true_iff.mp typed
  cases found : m.slots[i]? with
  | none => simp [Resource.shape, found] at slot
  | some opt =>
    cases opt with
    | none => simp [Resource.shape, found] at slot
    | some owner =>
      obtain ⟨id, policy⟩ := owner
      have kind : policy = .mustFinish := by simpa [Resource.shape, found] using slot
      subst policy
      let frame := {m with slots := m.slots.set i none}
      let s : State Action Outcome Nat :=
        ⟨Concurrent.Example.handoff, .worker (protect api recovery q body), x, []⟩
      have fresh : () ∉ Concurrent.Example.handoff.bags .finished := by decide
      have ready : Valid api rep post s := .active q state program rfl fresh
      obtain ⟨t, ran, held, legal⟩ := all_schedules (s := s) Interface.Settlement.implements
        Concurrent.Example.handoff_valid ready events
      refine ⟨⟨frame, id, t⟩, ?_, ?_, held, legal, rfl⟩
      · dsimp only [s] at ran
        simp [execute, Transfer.detach, found, ran, frame]
      · exact ((Resource.clear_perm found).symm.append_right _).trans parent

/-- Includes intermediate states, even while a cleanup query is unavailable. -/
theorem applied_at_most_once (valid : Valid api rep post s) : s.external ≤ 1 := by
  cases valid with
  | active q holds _ _ _ => cases q <;> simp_all [rep]
  | done r holds _ _ => cases r <;> simp_all [post]

def terminal : Outcome → Terminal
  | .applied => .finish
  | .unapplied => .abort

/-- Returning to the parent requires both tasks to exit and the protocol
    receipt to exist. A parked reaper cannot pass this join. -/
def collect (g : Group) : Option (Outcome × Machine) := do
  let w := g.process.workers
  if (w.program 0).isNone && (w.program 1).isNone && (() ∈ w.bags .finished) then
    let [r] := g.process.receipts | none
    return (r, {g.frame with receipts := ⟨g.id, terminal r⟩ :: g.frame.receipts})
  else none

theorem collect_sound (part : Partition g) (valid : Valid api rep post g.process)
    (out : collect g = some (r, m)) :
    post r g.process.external ∧ Accounted m ∧ m.slots = g.frame.slots ∧
      m.receipts = ⟨g.id, terminal r⟩ :: g.frame.receipts := by
  by_cases finished : () ∈ g.process.workers.bags .finished
  · obtain ⟨r', log, correct⟩ := completed valid finished
    simp [collect, log, finished] at out
    obtain ⟨_, rfl, rfl⟩ := out
    exact ⟨correct, List.perm_middle.trans part, rfl, rfl⟩
  · simp [collect, finished] at out

private def localMachine := ({} : Machine).enter (some .mustFinish)
private def demo (q : Phase) (x : Nat) (job : Code Action Outcome) :=
  execute localMachine 0 q x job

private def lostAck : List (Event Unit × Option Network) :=
  [(.run 0, none), (.run 0, none), (.run 1, none), (.run 1, some ⟨true, false⟩)]

private def stopped : List (Event Unit × Option Network) :=
  lostAck ++ [(.cancelTask 1, none), (.completeCleanup (), none)]

private def resolve : List (Event Unit × Option Network) :=
  [(.completeCleanup (), some ⟨false, false⟩), (.completeCleanup (), none), (.completeCleanup (), none)]

-- Commit really happened. Before the definitive query, the reaper owns this
-- token and there is no protocol receipt or local terminal receipt to collect.
example : accepts (Resource.shape localMachine.slots) 0 .fresh settle = true := rfl
example : (demo .fresh 0 settle stopped).map
    (fun g => (g.process.external, g.process.workers.bags .cleanup, g.process.receipts, (collect g).isNone)) =
    some (1, [()], [], true) := rfl

private def observed (g : Group) := (g.process.external,
  (collect g).map (fun (r, m) => (r, m.receipts)))

example : (demo .fresh 0 settle (stopped ++ resolve)).map observed =
    some (1, some (.applied, [⟨0, .finish⟩])) := rfl

-- The ordinary worker can also settle after the lost acknowledgment.
private def normal : List (Event Unit × Option Network) :=
  [(.run 1, some ⟨true, true⟩), (.run 1, none), (.run 1, none)]
example : (demo .fresh 0 settle (lostAck ++ normal)).map observed =
    some (1, some (.applied, [⟨0, .finish⟩])) := rfl

-- The *same schedule* on the raw retrying program produces two externally
-- visible applications and a single locally plausible-looking finish.
example : accepts (Resource.shape localMachine.slots) 0 .fresh blindRetry = false := rfl
example : (demo .fresh 0 blindRetry (lostAck ++ normal)).map observed =
    some (2, some (.applied, [⟨0, .finish⟩])) := rfl

-- An already uncertain transaction can sit in a mailbox. Cancellation in this
-- state selects reconciliation. The attempt was never applied, so the reaper
-- abandons it and returns a typed unapplied outcome.
private def queued : List (Event Unit × Option Network) :=
  [(.run 0, none), (.run 0, none), (.closeMailbox 5, none), (.run 1, none),
   (.completeCleanup (), some ⟨false, false⟩), (.completeCleanup (), some ⟨false, false⟩),
   (.completeCleanup (), none)]
example : accepts (Resource.shape localMachine.slots) 0 .uncertain reconcile = true := rfl
example : (demo .uncertain 0 reconcile queued).map observed =
    some (0, some (.unapplied, [⟨0, .abort⟩])) := rfl

-- A valid worker body cannot rescue a cleanup policy that blindly abandons an
-- uncertain transaction when its owner is cancelled.
example : Interface.check api .fresh settle = true ∧
    (protect api (fun _ => abandon) .fresh settle).check api .fresh = false := ⟨rfl, rfl⟩

end Transaction
end Colang.TaskProtocol
