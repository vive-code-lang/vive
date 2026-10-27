import Vive.Transfer

namespace DynamicAdmission
open Vive Concurrent

/-- The two counters are independent. A group can contain any positive number of jobs. -/
structure Pool where
  nextId : Nat
  nextTask : Nat
  world : World Nat

def issued (next id : Nat) : Bool := decide (id < next)

structure Valid (p : Pool) : Prop where
  custody : Concurrent.Valid (issued p.nextId) p.world
  vacant : ∀ a, p.nextTask ≤ a → p.world.program a = none

private def give (bags : Bags Nat) (id first : Nat) (p : Place) : List Nat :=
  if p = .task first then id :: bags p else bags p

/-- The local checker already works over the single symbolic resource `Fin 1`.
    Only the job operands are renamed when the runtime grants a fresh owner.
    The new group shares the existing mailboxes, cleanup and finished bags. -/
def admit (p : Pool) (jobs : Transfer.Jobs 1) : Pool :=
  let group := Transfer.workers [p.nextId] jobs
  let installed : World Nat := { p.world with
    bags := give p.world.bags p.nextId p.nextTask
    program := fun a => if p.nextTask ≤ a ∧ a < p.nextTask + jobs.length then
      group.program (a - p.nextTask) else p.world.program a }
  ⟨p.nextId + 1, p.nextTask + jobs.length, installed⟩

private theorem give_accounted (ok : Accounted (issued n) bags) (first : Nat) :
    Accounted (issued (n+1)) (give bags n first) := by
  obtain ⟨old, rep, supply⟩ := ok
  unfold Represents at rep
  have absent : old n = none := by
    cases h : old n with
    | none => rfl
    | some p => have eq := supply n; simp [h, issued] at eq
  let owner := fun i => if i = n then some (Place.task first) else old i
  refine ⟨owner, ?_, ?_⟩
  · intro i p
    by_cases same : i = n
    · subst i
      by_cases target : p = .task first <;>
        simp [give, owner, target, List.count_cons, rep, absent, eq_comm]
    · by_cases target : p = .task first <;>
        simp [give, owner, target, same, Ne.symm same, List.count_cons, rep]
  · intro i
    by_cases same : i = n
    · subst i; simp [owner, issued]
    · have lt : (i < n+1) ↔ i < n := by omega
      simpa [owner, same, issued, lt] using supply i

theorem admit_valid {p : Pool} (valid : Valid p) {jobs : Transfer.Jobs 1}
    (checked : Transfer.checkJobs jobs = true) : Valid (admit p jobs) := by
  have count : 0 < jobs.length := by
    cases jobs with
    | nil => change false = true at checked; contradiction
    | cons => simp
  have group := Transfer.workers_valid (ids := [p.nextId]) rfl (by simp) checked
  refine ⟨⟨give_accounted valid.custody.accounted _, ?_, ?_⟩, ?_⟩
  · intro a
    change accepts (give p.world.bags p.nextId p.nextTask (.task a))
      ((if p.nextTask ≤ a ∧ a < p.nextTask + jobs.length then
        (Transfer.workers [p.nextId] jobs).program (a-p.nextTask) else p.world.program a).getD []) = true
    by_cases inside : p.nextTask ≤ a ∧ a < p.nextTask + jobs.length
    · rw [if_pos inside]
      have empty := no_handles_after_exit valid.custody (valid.vacant a inside.1)
      have shape : give p.world.bags p.nextId p.nextTask (.task a) =
          (Transfer.workers [p.nextId] jobs).bags (.task (a-p.nextTask)) := by
        by_cases first : a = p.nextTask
        · subst a; simp [give, Transfer.workers, empty]
        · have nonzero : a - p.nextTask ≠ 0 := by omega
          simp [give, Transfer.workers, first, nonzero, empty]
      rw [shape]
      exact group.checked _
    · rw [if_neg inside]
      have other : a ≠ p.nextTask := by omega
      simpa [give, other] using valid.custody.checked a
  · intro q closed
    simpa [admit, give] using valid.custody.closedEmpty q closed
  · intro a high
    change p.nextTask + jobs.length ≤ a at high
    have outside : ¬ (p.nextTask ≤ a ∧ a < p.nextTask + jobs.length) := by omega
    simpa [admit, outside] using valid.vacant a (by omega)

inductive Event where
  | admit (jobs : Transfer.Jobs 1)
  | schedule (events : List (Concurrent.Event Nat))

def Event.checked : Event → Bool
  | .admit jobs => Transfer.checkJobs jobs
  | .schedule _ => true

def step (p : Pool) : Event → Except Fault Pool
  | .admit jobs => pure (admit p jobs)
  | .schedule es => do return {p with world := ← Concurrent.run p.world es}

def run : Pool → List Event → Except Fault Pool
  | p, [] => pure p
  | p, e::es => do run (← step p e) es

/-- Arbitrarily many admissions may occur between ordinary scheduler events.
    Code is checked against local formal positions, once per submitted template. -/
theorem all_histories {p : Pool} (valid : Valid p) (events : List Event)
    (accepted : events.all Event.checked = true) :
    ∃ last, run p events = .ok last ∧ Valid last := by
  induction events generalizing p with
  | nil => exact ⟨p, rfl, valid⟩
  | cons e rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp accepted
    have first : ∃ next, step p e = .ok next ∧ Valid next := by
      cases e with
      | admit jobs => exact ⟨admit p jobs, rfl, admit_valid valid head⟩
      | schedule es =>
        obtain ⟨w, ran, safe⟩ := Concurrent.all_schedules valid.custody es
        refine ⟨{p with world := w}, ?_, safe, ?_⟩
        · simp only [step, ran, bind, Except.bind, pure, Except.pure]
        · intro a future
          exact program_stays_absent (valid.vacant a future) ran
    obtain ⟨next, first, safe⟩ := first
    obtain ⟨last, later, good⟩ := ih safe tail
    exact ⟨last, by simp only [run, first, bind, Except.bind, later], good⟩

def empty : Pool := ⟨0,0,⟨fun _ => [], fun _ => none, fun _ => true⟩⟩

theorem empty_valid : Valid empty := by
  refine ⟨⟨⟨fun _ => none, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro k p; simp [empty]
  · intro k; simp [issued, empty]
  · intro a; rfl
  · intro q closed; cases closed
  · intro a _; rfl

def allocations : List Event → Nat
  | [] => 0
  | .admit _ :: es => allocations es + 1
  | .schedule _ :: es => allocations es

/-- The supply is independently counted from the accepted admissions. -/
theorem allocation_count {p last : Pool} {es : List Event} (ran : run p es = .ok last) :
    last.nextId = p.nextId + allocations es := by
  induction es generalizing p with
  | nil => cases ran; rfl
  | cons e es ih =>
    cases e with
    | admit jobs =>
      change run (admit p jobs) es = .ok last at ran
      have h := ih ran
      simpa [admit, allocations, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | schedule turns =>
      cases tick : Concurrent.run p.world turns with
      | error fault => simp [run, step, tick, bind, Except.bind] at ran
      | ok w =>
        simp only [run, step, tick, bind, Except.bind, pure, Except.pure] at ran
        exact ih (p := {p with world := w}) ran

/-- At the end of every finite prefix starting empty, every admitted identity
    occurs exactly once in one place, including the case of pending cleanup. -/
theorem each_issued (es : List Event) (accepted : es.all Event.checked = true) :
    ∃ last, run empty es = .ok last ∧
      ∀ r, r < allocations es → ∃ p, (last.world.bags p).count r = 1 ∧
        ∀ q, q ≠ p → (last.world.bags q).count r = 0 := by
  obtain ⟨last, ran, valid⟩ := all_histories empty_valid es accepted
  have bound : last.nextId = allocations es := by simpa [empty] using allocation_count ran
  refine ⟨last, ran, ?_⟩
  intro r allocated
  have supply : issued last.nextId r = true := by simp [issued, bound, allocated]
  obtain ⟨p, held⟩ := Concurrent.never_lost valid.custody supply
  refine ⟨p, held, ?_⟩
  intro q other
  by_cases zero : (last.world.bags q).count r = 0
  · exact zero
  · exact False.elim (other (Concurrent.exclusive valid.custody (r := r)
      (List.count_pos_iff.mp (Nat.pos_of_ne_zero zero))
      (List.count_pos_iff.mp (by omega : 0 < (last.world.bags p).count r))))

private def handoff : Transfer.Jobs 1 := [[.send 5 0],[.receive 5 0,.release 0]]

private def interleaved : List Event := [
  .admit handoff, .schedule [.run 0], .admit handoff,
  .schedule [.run 2, .run 1, .run 3, .completeCleanup 0, .cancelTask 1, .run 3,
             .closeMailbox 5, .completeCleanup 1, .completeCleanup 1, .completeCleanup 0,
             .run 0, .run 2, .run 3]]

example : interleaved.all Event.checked = true := rfl

/-- Two acquisitions use the same mailbox. One receiver is cancelled after
    taking the older identity; the younger receiver releases normally. -/
theorem interleaved_receipts :
    (run empty interleaved).toOption.map (fun p => (p.nextId,p.nextTask,
      p.world.bags (.mailbox 5), p.world.bags .cleanup, p.world.bags .finished)) =
      some (2,4,[],[],[0,1]) := rfl

/-- A late cancellation of the older sender cannot cancel the newly admitted one. -/
theorem old_cancel :
    (run empty [.admit handoff, .schedule [.run 0], .admit handoff, .schedule [.cancelTask 0]]).toOption.map
      (fun p => (p.world.bags (.task 2),p.world.bags (.mailbox 5))) = some ([1],[0]) := rfl

/-- Reusing a logical resource ID while both groups are live gives two owners.
    Each job template is locally accepted, so freshness at admission matters. -/
theorem reused_id_invalid : ¬ Valid (admit {admit empty handoff with nextId := 0} handoff) := by
  intro valid
  have overlap : Place.task 0 = .task 2 := Concurrent.exclusive valid.custody (r := 0)
    (by decide) (by decide)
  contradiction

/-- Reusing live task slots overwrites their programs while retaining their old
    obligations. The raw scheduler reaches its real leaked-at-exit fault. -/
theorem reused_task_fault :
    let reused := admit {admit empty handoff with nextTask := 0} handoff
    Concurrent.run reused.world [.run 0,.run 0] = .error .leakedAtExit := rfl

private def unmatched : Transfer.Jobs 1 := [[.send 5 0,.receive 6 0,.release 0]]
private def waiting := ((Concurrent.tick (admit empty unmatched).world (.run 0)).toOption.getD empty.world)
private theorem waiting_tick : Concurrent.tick waiting (.run 0) = .ok waiting := rfl

/-- Local checking admits a send to one mailbox followed by a receive from
    another. Running the only worker repeatedly leaves the resource held. -/
theorem checked_stranded (turns : Nat) :
    Transfer.checkJobs unmatched = true ∧
    Concurrent.tick (admit empty unmatched).world (.run 0) = .ok waiting ∧
    waiting.bags (.mailbox 5) = [0] ∧ waiting.bags .finished = [] ∧
    Concurrent.run waiting (List.replicate turns (.run 0)) = .ok waiting := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  induction turns with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, Concurrent.run, waiting_tick, Except.bind, ih]

end DynamicAdmission

#print axioms DynamicAdmission.admit_valid
#print axioms DynamicAdmission.all_histories
#print axioms DynamicAdmission.allocation_count
#print axioms DynamicAdmission.each_issued
#print axioms DynamicAdmission.interleaved_receipts
#print axioms DynamicAdmission.old_cancel
#print axioms DynamicAdmission.reused_id_invalid
#print axioms DynamicAdmission.reused_task_fault
#print axioms DynamicAdmission.checked_stranded
