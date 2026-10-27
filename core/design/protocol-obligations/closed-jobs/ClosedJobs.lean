import Vive.Transfer

namespace ClosedJobs
open Vive Concurrent

variable {R : Type} [DecidableEq R]

theorem not_ready {w : World R} {a : Nat} (blocked : ready w a = false) :
    tick w (.run a) = .ok w := by
  cases pc : w.program a with
  | none => simp [tick, pc]
  | some code =>
    cases code with
    | nil => simp [ready, pc] at blocked
    | cons op rest =>
      cases op with
      | send | release => simp [ready, pc] at blocked
      | receive q r =>
        simp [ready, pc] at blocked
        simp [tick, pc, blocked.1, blocked.2]

def terminal (n : Nat) (r : R) (w : World R) : Bool :=
  (List.range n).all (fun a => (w.program a).isNone) &&
    decide (r ∈ w.bags .cleanup ∨ r ∈ w.bags .finished)

private def runnable (n : Nat) (w : World R) := (List.range n).filter (ready w)

def certify (n : Nat) (r : R) : Nat → World R → Bool
  | 0, w => terminal n r w
  | fuel+1, w => terminal n r w ||
      (!(runnable n w).isEmpty && (runnable n w).all fun a =>
        match tick w (.run a) with
        | .error _ => false
        | .ok next => certify n r fuel next)

theorem certify_terminal {w : World R} (done : terminal n r w = true) :
    certify n r fuel w = true := by cases fuel <;> simp [certify,done]

theorem certify_turns {w : World R} (available : ∃ a, a < n ∧ ready w a = true)
    (all : ∀ a, a < n → ready w a = true →
      ∃ next, tick w (.run a) = .ok next ∧ certify n r fuel next = true) :
    certify n r (fuel+1) w = true := by
  cases done : terminal n r w with
  | true => exact certify_terminal done
  | false =>
    obtain ⟨a,inside,on⟩ := available
    have mem : a ∈ runnable n w := List.mem_filter.mpr ⟨List.mem_range.mpr inside,on⟩
    have has : (runnable n w).isEmpty = false := by
      cases xs : runnable n w <;> simp_all
    simp only [certify,done,Bool.false_or,has,Bool.not_false,Bool.true_and,List.all_eq_true]
    intro b member
    obtain ⟨inList,enabled⟩ := List.mem_filter.mp member
    obtain ⟨next,step,ok⟩ := all b (List.mem_range.mp inList) enabled
    simp [step,ok]

private theorem finished_stutter {n a : Nat} {w : World R} (done : terminal n r w = true) (inside : a < n) :
    tick w (.run a) = .ok w ∧ ready w a = false := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp done).1 a (List.mem_range.mpr inside)
  cases p : w.program a with
  | none => simp [tick, ready, p]
  | some code => simp [p] at h

private theorem branches {n fuel : Nat} {w : World R} (accepted : certify n r (fuel+1) w = true)
    (active : terminal n r w = false) : (runnable n w).isEmpty = false ∧
    ∀ a ∈ runnable n w, ∃ next, tick w (.run a) = .ok next ∧ certify n r fuel next = true := by
  simp only [certify, active, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at accepted
  refine ⟨accepted.1, ?_⟩
  intro a mem
  have h := List.all_eq_true.mp accepted.2 a mem
  cases turn : tick w (.run a) with
  | error => simp [turn] at h
  | ok next => exact ⟨next,rfl,by simpa [turn] using h⟩

theorem certify_choice {w : World R} (accepted : certify n r (fuel+1) w = true)
    (active : terminal n r w = false) (inside : a < n) (enabled : ready w a = true) :
    ∃ next, tick w (.run a) = .ok next ∧ certify n r fuel next = true :=
  (branches accepted active).2 a (List.mem_filter.mpr ⟨List.mem_range.mpr inside,enabled⟩)

theorem completion_available {n fuel : Nat} {w : World R} (accepted : certify n r fuel w = true) :
    terminal n r w = true ∨ ∃ a, a < n ∧ ready w a = true ∧
      ∃ next, tick w (.run a) = .ok next := by
  cases done : terminal n r w with
  | true => exact Or.inl rfl
  | false =>
    cases fuel with
    | zero => simp [certify, done] at accepted
    | succ fuel =>
      obtain ⟨nonempty, all⟩ := branches accepted done
      cases actors : runnable n w with
      | nil => simp [actors] at nonempty
      | cons a rest =>
        have mem : a ∈ runnable n w := actors ▸ List.mem_cons_self
        obtain ⟨inside, enabled⟩ := List.mem_filter.mp mem
        obtain ⟨next, step, _⟩ := all a mem
        exact Or.inr ⟨a,List.mem_range.mp inside,enabled,next,step⟩

private theorem after_turn {n fuel a : Nat} {w : World R} (accepted : certify n r fuel w = true)
    (inside : a < n) : ∃ next remaining, tick w (.run a) = .ok next ∧ certify n r remaining next = true := by
  cases done : terminal n r w with
  | true => exact ⟨w,fuel,(finished_stutter done inside).1,accepted⟩
  | false =>
    cases enabled : ready w a with
    | false => exact ⟨w,fuel,not_ready enabled,accepted⟩
    | true =>
      cases fuel with
      | zero => simp [certify, done] at accepted
      | succ fuel =>
        have mem : a ∈ runnable n w := List.mem_filter.mpr ⟨List.mem_range.mpr inside,enabled⟩
        obtain ⟨next, take, good⟩ := (branches accepted done).2 a mem
        exact ⟨next,fuel,take,good⟩

/-- All actual finite prefixes, including attempts to run a blocked receiver,
    end either terminal or with an actual enabled local turn. -/
theorem no_stranded_prefix {n fuel : Nat} {w : World R} (accepted : certify n r fuel w = true)
    (turns : List Nat) (inside : ∀ a ∈ turns, a < n) :
    ∃ final, Concurrent.run w (turns.map Event.run) = .ok final ∧
      (terminal n r final = true ∨ ∃ a, a < n ∧ ready final a = true ∧
        ∃ next, tick final (.run a) = .ok next) := by
  induction turns generalizing w fuel with
  | nil => exact ⟨w,rfl,completion_available accepted⟩
  | cons a rest ih =>
    obtain ⟨next, remaining, ran, good⟩ := after_turn accepted (inside a List.mem_cons_self)
    obtain ⟨final, sim, can⟩ := ih good (fun b mem => inside b (List.mem_cons_of_mem _ mem))
    exact ⟨final, by simpa [Concurrent.run, ran, Except.bind] using sim, can⟩

/-- From every accepted state there is an actual suffix to terminal custody,
    with at most `fuel` non-stuttering local turns. -/
theorem reaches_terminal {n fuel : Nat} {w : World R} (accepted : certify n r fuel w = true) :
    ∃ turns : List Nat, turns.length ≤ fuel ∧ (∀ a ∈ turns, a < n) ∧
      ∃ final, Concurrent.run w (turns.map Event.run) = .ok final ∧ terminal n r final = true := by
  induction fuel generalizing w with
  | zero => exact ⟨[], by simp, by simp, w,rfl,accepted⟩
  | succ fuel ih =>
    cases done : terminal n r w with
    | true => exact ⟨[],by simp,by simp,w,rfl,done⟩
    | false =>
      obtain endOrReady := completion_available accepted
      rcases endOrReady with finish | ⟨a,inside,enabled,_⟩
      · simp [done] at finish
      · have mem : a ∈ runnable n w := List.mem_filter.mpr ⟨List.mem_range.mpr inside,enabled⟩
        obtain ⟨next,take,good⟩ := (branches accepted done).2 a mem
        obtain ⟨turns, length, locals, final, ran, finish⟩ := ih good
        exact ⟨a::turns, by simpa using Nat.succ_le_succ length,
          by simpa [inside] using locals, final, by simpa [Concurrent.run,take,Except.bind] using ran, finish⟩

/-- A logical turn is counted only when the selected task is ready. -/
inductive Advances (n : Nat) : World R → List Nat → World R → Prop where
  | nil (w) : Advances n w [] w
  | step {a : Nat} {w next final : World R} : a < n → ready w a = true →
      tick w (.run a) = .ok next → Advances n next rest final → Advances n w (a::rest) final

theorem Advances.raw {n : Nat} {w final : World R} {turns : List Nat} (h : Advances n w turns final) :
    Concurrent.run w (turns.map Event.run) = .ok final := by
  induction h with
  | nil => rfl
  | step _ _ take _ ih => simpa [Concurrent.run,take,Except.bind] using ih

/-- Every sequence that spends the whole budget on ready tasks has terminated. -/
theorem bounded_advances {n fuel : Nat} {w final : World R} (accepted : certify n r fuel w = true)
    {turns : List Nat} (taken : Advances n w turns final) (spent : fuel ≤ turns.length) :
    terminal n r final = true := by
  induction taken generalizing fuel with
  | nil =>
    have zero : fuel = 0 := by simpa using spent
    subst fuel
    exact accepted
  | @step rest a w next final inside enabled ran tail ih =>
    have active : terminal n r w = false := by
      cases done : terminal n r w with
      | false => rfl
      | true => have off := (finished_stutter done inside).2; simp_all
    cases fuel with
    | zero => simp [certify, active] at accepted
    | succ fuel =>
      have mem : a ∈ runnable n w := List.mem_filter.mpr ⟨List.mem_range.mpr inside,enabled⟩
      obtain ⟨other,take,good⟩ := (branches accepted active).2 a mem
      rw [ran] at take
      cases take
      exact ih good (by simpa using spent)

def jobBudget (jobs : Transfer.Jobs 1) := (jobs.map (fun ops => ops.length+1)).sum

def closedAt (id : Nat) (jobs : Transfer.Jobs 1) : Bool := Transfer.checkJobs jobs &&
  certify jobs.length id (jobBudget jobs) (Transfer.workers [id] jobs)

private theorem ready_relabel {S : Type} [DecidableEq S] (f : R → S)
    (inj : ∀ {x y}, f x = f y → x = y) (w : World R) (a : Nat) :
    ready (w.relabel f) a = ready w a := by
  cases pc : w.program a with
  | none => simp [World.relabel, ready, pc]
  | some code =>
    cases code with
    | nil => simp [World.relabel, ready, pc]
    | cons op rest =>
      cases op <;> simp [World.relabel, ready, pc, Op.relabel, relabel_mem f inj]

private theorem terminal_relabel {S : Type} [DecidableEq S] (f : R → S)
    (inj : ∀ {x y}, f x = f y → x = y) (w : World R) (n : Nat) (r : R) :
    terminal n (f r) (w.relabel f) = terminal n r w := by
  have inactive (a : Nat) : ((w.relabel f).program a).isNone = (w.program a).isNone := by
    cases pc : w.program a <;> simp [World.relabel, pc]
  simp only [terminal, inactive]
  simp [World.relabel, relabel_mem f inj]

theorem certify_relabel {S : Type} [DecidableEq S] (f : R → S)
    (inj : ∀ {x y}, f x = f y → x = y) (n fuel : Nat) (r : R) (w : World R) :
    certify n (f r) fuel (w.relabel f) = certify n r fuel w := by
  induction fuel generalizing w with
  | zero => exact terminal_relabel f inj w n r
  | succ fuel ih =>
    have runs : runnable n (w.relabel f) = runnable n w :=
      List.filter_congr (fun a _ => ready_relabel f inj w a)
    simp only [certify, terminal_relabel f inj, runs, tick_run_relabel f inj]
    congr 3
    funext a
    cases h : tick w (.run a) <;> simp [Except.map, ih]

/-- A library can check the formal group once, before any runtime ID is known. -/
theorem check_once (id : Nat) (jobs : Transfer.Jobs 1) : closedAt id jobs = closedAt 0 jobs := by
  let f (x : Nat) := x + id
  have inj : ∀ {x y}, f x = f y → x = y := fun {_ _} h => Nat.add_right_cancel h
  have workers := Transfer.workers_relabel [0] jobs rfl f
  have eq := certify_relabel f inj jobs.length (jobBudget jobs) 0 (Transfer.workers [0] jobs)
  rw [workers] at eq
  simpa [closedAt, f, eq] using congrArg (fun b => Transfer.checkJobs jobs && b) eq

private def handoff : Transfer.Jobs 1 := [[.send 5 0],[.receive 5 0,.release 0]]
private def unmatched : Transfer.Jobs 1 := [[.send 5 0,.receive 6 0,.release 0]]
private def relay (lastBox : Nat) : Transfer.Jobs 1 := [
  [.send 5 0,.receive 6 0,.send lastBox 0], [.receive 5 0,.send 6 0], [.receive lastBox 0,.release 0]]

example : closedAt 19 handoff = true := rfl
example : Transfer.checkJobs unmatched = true ∧ closedAt 19 unmatched = false := ⟨rfl,rfl⟩
example : closedAt 19 [[.send 5 0]] = false := rfl
example : closedAt 19 (relay 7) = true ∧ closedAt 19 (relay 5) = false := ⟨rfl,rfl⟩

/-- In the refused relay one order really finishes; searching a single favorable
    order would erroneously grant the closed protocol. -/
theorem lucky_relay :
    let w := Transfer.workers [19] (relay 5)
    ((Concurrent.run w ([0,1,1,0,0,2,2,0,1,2].map Event.run)).toOption.map (terminal 3 19)) = some true ∧
    ((Concurrent.run w ([0,2,2,2].map Event.run)).toOption.map (fun s =>
      (terminal 3 19 s,(runnable 3 s).isEmpty))) = some (false,true) := ⟨rfl,rfl⟩

end ClosedJobs

#print axioms ClosedJobs.no_stranded_prefix
#print axioms ClosedJobs.reaches_terminal
#print axioms ClosedJobs.bounded_advances
#print axioms ClosedJobs.lucky_relay
#print axioms ClosedJobs.check_once
