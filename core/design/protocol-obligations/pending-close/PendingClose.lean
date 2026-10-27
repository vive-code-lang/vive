import Vive.TaskProtocol

namespace PendingClose
open Vive Vive.Interface

inductive Phase where
  | live | pending | answered (ok : Bool) | permitted (ok : Bool) | released (ok : Bool)
  deriving DecidableEq

inductive Op where
  | submit | observe | permit | release
  deriving DecidableEq

def api : Spec Phase Op Bool where
  rule
    | .live, .submit => some (.only true .pending)
    | .pending, .observe => some (.both (.answered true) (.answered false))
    | .answered b, .permit => some (.only true (.permitted b))
    | .permitted b, .release => some (.only true (.released b))
    | _, _ => none
  finish
    | .released b, result => b == result
    | _, _ => false

inductive Mark where
  | permit (id : Nat) | release (id : Nat)
  deriving Repr, DecidableEq

structure Wire where
  submitted : List Nat
  answer : Option Bool
  terminal : List Mark
  deriving Repr, DecidableEq

def image (id : Nat) : Phase → Wire
  | .live => ⟨[], none, []⟩
  | .pending => ⟨[id], none, []⟩
  | .answered b => ⟨[id], some b, []⟩
  | .permitted b => ⟨[id], some b, [.permit id]⟩
  | .released b => ⟨[id], some b, [.permit id, .release id]⟩

def rep (id : Nat) (q : Phase) (x : Wire) := x = image id q
def post (id : Nat) (b : Bool) (x : Wire) := x = image id (.released b)

/-- Both external effects append on every invocation, including duplicates. -/
def invoke (id : Nat) : Op → Wire → Bool → Option (Bool × Wire)
  | .submit, x, _ => some (true, {x with submitted := x.submitted ++ [id]})
  | .observe, x, b => some (b, {x with answer := some b})
  | .permit, x, _ => some (true, {x with terminal := x.terminal ++ [.permit id]})
  | .release, x, _ => some (true, {x with terminal := x.terminal ++ [.release id]})

theorem implements (id : Nat) : Implements api (invoke id) (rep id) (post id) where
  step := by
    intro s op o x e h rule
    rcases h with rfl
    cases s <;> cases op <;> simp [api] at rule <;> subst o
    · exact ⟨true, _, .pending, rfl, rfl, rfl⟩
    · cases e <;> exact ⟨_, _, _, rfl, rfl, rfl⟩
    · exact ⟨true, _, _, rfl, rfl, rfl⟩
    · exact ⟨true, _, _, rfl, rfl, rfl⟩
  exit := by
    intro s r x h ok
    rcases h with rfl
    cases s <;> simp [api] at ok
    subst_vars
    rfl

def release (b : Bool) : Code Op Bool := .call .release (.ret b) (.ret b)
def finish (b : Bool) : Code Op Bool := .call .permit (release b) (release b)
def observe : Code Op Bool := .call .observe (finish true) (finish false)
def start : Code Op Bool := .call .submit observe (.ret false)

def cleanup : Phase → Code Op Bool
  | .live => start
  | .pending => observe
  | .answered b => finish b
  | .permitted b => release b
  | .released b => .ret b

def worker := TaskProtocol.protect api cleanup .live start
theorem worker_checked : worker.check api .live = true := rfl
theorem no_restart : check api .pending start = false := rfl
theorem no_early_release (b : Bool) : check api (.answered b) (release b) = false := rfl

def initial (id : Nat) : TaskProtocol.State Op Bool Wire :=
  ⟨Concurrent.Example.handoff, .worker worker, image id .live, []⟩

/-- The old no-response tick alone cannot describe an externally observed
    first send. It leaves both the residual program and the wire untouched. -/
theorem bare_wait (id : Nat) :
    TaskProtocol.advance (invoke id) (.worker worker) (image id .live) none =
      some (.more (.worker worker) (image id .live)) := rfl

/-- One successful submission followed by a poll without an answer makes
    the already-sent ticket observable. Recovery from this residual cursor
    observes the same ticket without executing submit again. -/
theorem split_first_pending (id : Nat) :
    (do
      let .more afterSubmit w ← TaskProtocol.advance (invoke id) (.worker worker)
          (image id .live) (some true) | none
      TaskProtocol.advance (invoke id) afterSubmit.recover w none) =
        some (.more (.reaper observe) (image id .pending)) := rfl

theorem retry_duplicate (id : Nat) :
    ((invoke id .submit (image id .pending) false).map (fun (_, x) => x.submitted)) =
      some [id, id] := rfl

def TerminalHistory (id : Nat) (marks : List Mark) : Prop :=
  marks = [] ∨ marks = [.permit id] ∨ marks = [.permit id, .release id]

theorem at_most_one {id : Nat} {s : TaskProtocol.State Op Bool Wire}
    (valid : TaskProtocol.Valid api (rep id) (post id) s) :
    (s.external.submitted = [] ∨ s.external.submitted = [id]) ∧
    TerminalHistory id s.external.terminal := by
  cases valid with
  | active q h _ _ _ =>
    change s.external = image id q at h
    rw [h]
    cases q <;> simp [image, TerminalHistory]
  | done b h _ _ =>
    change s.external = image id (.released b) at h
    rw [h]
    exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩

/-- For every finite schedule admitted by the actual task machine, completion
    records one submission, the observed answer, permission for the same
    ticket and its terminal release, in order. An unfinished cleanup cannot
    publish a receipt. -/
theorem schedules (id : Nat) (events : List (Concurrent.Event Unit × Option Bool)) :
    ∃ s, TaskProtocol.run (invoke id) (initial id) events = some s ∧
      TaskProtocol.Custody s.workers ∧
      ((s.external.submitted = [] ∨ s.external.submitted = [id]) ∧
       TerminalHistory id s.external.terminal) ∧
      (() ∈ s.workers.bags .finished →
        ∃ b, s.receipts = [b] ∧ s.external = ⟨[id], some b, [.permit id, .release id]⟩) ∧
      (() ∈ s.workers.bags .cleanup → s.receipts = []) := by
  have valid : TaskProtocol.Valid api (rep id) (post id) (initial id) :=
    .active .live rfl worker_checked rfl (by change () ∉ Concurrent.Example.handoff.bags .finished; decide)
  obtain ⟨s, run, custody, legal⟩ := TaskProtocol.all_schedules (s := initial id) (implements id)
    Concurrent.Example.handoff_valid valid events
  exact ⟨s, run, custody, at_most_one legal, fun done => TaskProtocol.completed legal done,
    TaskProtocol.pending custody legal⟩

private def prefixEvents : List (Concurrent.Event Unit × Option Bool) :=
  [(.run 0, none), (.run 0, none), (.run 1, none), (.run 1, some true)]
private def pendingEvents := prefixEvents ++
  [(.cancelTask 1, none), (.completeCleanup (), none), (.completeCleanup (), none)]
private def resolved (b : Bool) := pendingEvents ++
  [(.completeCleanup (), some b), (.completeCleanup (), some true),
   (.completeCleanup (), some true), (.completeCleanup (), none)]

-- Visible submission, cancellation, and multiple unresolved polls still
-- leave custody with the reaper and no receipt.
example : (TaskProtocol.run (invoke 19) (initial 19) pendingEvents).map
    (fun s => (s.external, s.workers.bags .cleanup, s.receipts)) =
    some (⟨[19], none, []⟩, [()], []) := rfl

theorem resolved_receipt (b : Bool) :
    (TaskProtocol.run (invoke 19) (initial 19) (resolved b)).map
      (fun s => (s.external, s.workers.bags .finished, s.receipts)) =
      some (⟨[19], some b, [.permit 19, .release 19]⟩, [()], [b]) := by cases b <;> rfl

/-- A reply already observed by the worker leaves a distinct holder for
    cleanup. Its terminal release and receipt are still outstanding. -/
theorem answer_then_cancel (b : Bool) :
    (TaskProtocol.run (invoke 19) (initial 19) (prefixEvents ++
      [(.run 1, some b), (.cancelTask 1, none), (.completeCleanup (), none)])).map
      (fun s => (s.external, s.workers.bags .cleanup, s.receipts)) =
      some (⟨[19], some b, []⟩, [()], []) := by cases b <;> rfl

theorem permitted_then_cancel (b : Bool) :
    (TaskProtocol.run (invoke 19) (initial 19) (prefixEvents ++
      [(.run 1, some b), (.run 1, some true), (.cancelTask 1, none),
       (.completeCleanup (), none)])).map
      (fun s => (s.external, s.workers.bags .cleanup, s.receipts)) =
      some (⟨[19], some b, [.permit 19]⟩, [()], []) := by cases b <;> rfl

end PendingClose

#print axioms PendingClose.schedules
#print axioms PendingClose.resolved_receipt
#print axioms PendingClose.answer_then_cancel
#print axioms PendingClose.permitted_then_cancel
