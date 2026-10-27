import ClosedJobs

namespace ClosedJobs
open Vive Concurrent

variable {R : Type} [DecidableEq R]

/-- An empty job still has an exit in the raw machine, but performs no resource operation. -/
def action (w : World R) (a : Nat) : Bool :=
  match (w.program a).getD [] with
  | [] => false
  | .receive q r :: _ => !w.mailboxOpen q || decide (r ∈ w.bags (.mailbox q))
  | _ => true

def settled (n : Nat) (r : R) (w : World R) : Bool :=
  (List.range n).all (fun a => ((w.program a).getD []).isEmpty) &&
    decide (r ∈ w.bags .cleanup ∨ r ∈ w.bags .finished)

def choices (n : Nat) (w : World R) := (List.range n).filter (action w)

def reduced (n : Nat) (r : R) : Nat → World R → Bool
  | 0, w => settled n r w
  | fuel+1, w => settled n r w ||
      (!(choices n w).isEmpty && (choices n w).all fun a =>
        match tick w (.run a) with
        | .error _ => false
        | .ok next => reduced n r fuel next)

private theorem next_action {w : World R} (h : action w a = true) :
    ∃ op rest, w.program a = some (op :: rest) ∧ ready w a = true := by
  cases pc : w.program a with
  | none => simp [action, pc] at h
  | some code =>
    cases code with
    | nil => simp [action, pc] at h
    | cons op rest =>
      refine ⟨op,rest,rfl,?_⟩
      cases op with
      | send | release => simp [ready,pc]
      | receive => simpa [ready,action,pc] using h

private theorem same_settled {w v : World R} (h : SameWork w v) :
    settled n r w = settled n r v := by simp [settled,h.code,h.bags]

private theorem same_choices {w v : World R} (h : SameWork w v) :
    choices n w = choices n v := by
  apply List.filter_congr
  intro a _
  simp [action,h.code,h.opened,h.bags]

private theorem reduced_branches {w : World R} (good : reduced n r (fuel+1) w = true)
    (active : settled n r w = false) : (choices n w).isEmpty = false ∧
    ∀ a ∈ choices n w, ∃ next, tick w (.run a) = .ok next ∧ reduced n r fuel next = true := by
  simp only [reduced,active,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at good
  refine ⟨good.1,?_⟩
  intro a mem
  have h := List.all_eq_true.mp good.2 a mem
  cases ran : tick w (.run a) with
  | error => simp [ran] at h
  | ok next => exact ⟨next,rfl,by simpa [ran] using h⟩

private theorem same_reduced {w v : World R} (h : SameWork w v)
    (good : reduced n r fuel w = true) : reduced n r fuel v = true := by
  induction fuel generalizing w v with
  | zero => simpa [reduced, same_settled h] using good
  | succ fuel ih =>
    cases done : settled n r w with
    | true => simp [reduced,← same_settled h, done]
    | false =>
      obtain ⟨nonempty, all⟩ := reduced_branches good done
      simp only [reduced, ← same_settled h, done, Bool.false_or, ← same_choices h,
        Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
      refine ⟨nonempty, ?_⟩
      intro a mem
      obtain ⟨op,rest,pc,_⟩ := next_action (List.mem_filter.mp mem).2
      obtain ⟨next,step,accept⟩ := all a mem
      obtain ⟨other,ran,eq⟩ := h.step pc step
      simp [ran,ih eq accept]

private theorem valid_turn {w next : World R} (typed : Valid issued w)
    (step : tick w (.run a) = .ok next) : Valid issued next := by
  obtain ⟨other,ran,valid⟩ := Concurrent.all_schedules typed [.run a]
  have eq : next = other := by simpa [Concurrent.run,step,Except.bind] using ran
  exact eq ▸ valid

private theorem after_raw {w : World R} (typed : Valid issued w)
    (good : reduced n r fuel w = true) (inside : a < n) :
    ∃ next remaining, tick w (.run a) = .ok next ∧ reduced n r remaining next = true := by
  cases enabled : ready w a with
  | false => exact ⟨w,fuel,not_ready enabled,good⟩
  | true =>
    cases pc : w.program a with
    | none => simp [ready, pc] at enabled
    | some code =>
      cases code with
      | nil =>
        have clean : w.bags (.task a) = [] := by simpa [pc,accepts] using typed.checked a
        obtain ⟨next,ran,unchanged⟩ := empty_exit pc clean
        exact ⟨next,fuel,ran,same_reduced unchanged good⟩
      | cons op rest =>
        have effect : action w a = true := by
          cases op with
          | send | release => simp [action,pc]
          | receive => simpa [action,ready,pc] using enabled
        have active : settled n r w = false := by
          cases d : settled n r w with
          | false => rfl
          | true =>
            have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp d).1 a (List.mem_range.mpr inside)
            simp [pc] at all
        cases fuel with
        | zero => simp [reduced,active] at good
        | succ fuel =>
          obtain ⟨next,step,ok⟩ := (reduced_branches good active).2 a
            (List.mem_filter.mpr ⟨List.mem_range.mpr inside,effect⟩)
          exact ⟨next,fuel,step,ok⟩

private theorem frontier {w : World R} (good : reduced n r fuel w = true)
    (live : terminal n r w = false) : ∃ a, a < n ∧ ready w a = true := by
  cases done : settled n r w with
  | true =>
    have halves := Bool.and_eq_true_iff.mp done
    have unfinished : (List.range n).all (fun a => (w.program a).isNone) = false := by
      simpa [terminal, halves.2] using live
    obtain ⟨a,mem,h⟩ := List.all_eq_false.mp unfinished
    have empty := List.all_eq_true.mp halves.1 a mem
    cases pc : w.program a with
    | none => simp [pc] at h
    | some code =>
      cases code with
      | nil => exact ⟨a,List.mem_range.mp mem,by simp [ready,pc]⟩
      | cons => simp [pc] at empty
  | false =>
    cases fuel with
    | zero => simp [reduced,done] at good
    | succ fuel =>
      have nonempty := (reduced_branches good done).1
      cases xs : choices n w with
      | nil => simp [xs] at nonempty
      | cons a rest =>
        have mem : a ∈ choices n w := xs ▸ List.mem_cons_self
        obtain ⟨inside,act⟩ := List.mem_filter.mp mem
        obtain ⟨_,_,_,can⟩ := next_action act
        exact ⟨a,List.mem_range.mp inside,can⟩

def remainingTurns (n : Nat) (w : World R) :=
  ((List.range n).map (fun a => remainingAt (w.program a))).sum

private theorem sum_change (xs : List Nat) (f g : Nat → Nat) (less : f a < g a)
    (others : ∀ b, b ≠ a → f b = g b) :
    (xs.map f).sum ≤ (xs.map g).sum ∧ (a ∈ xs → (xs.map f).sum < (xs.map g).sum) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨weak,strict⟩ := ih
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases eq : b = a
    · subst b
      exact ⟨by omega,fun _ => by omega⟩
    · rw [others b eq]
      exact ⟨by omega,fun mem => by have := strict (mem.resolve_left (Ne.symm eq)); omega⟩

private theorem fewer_turns {w next : World R} (inside : a < n) (can : ready w a = true)
    (step : tick w (.run a) = .ok next) : remainingTurns n next < remainingTurns n w := by
  obtain ⟨others,less⟩ := run_decreases can step
  exact (sum_change (List.range n) _ _ less (fun b diff =>
    congrArg remainingAt (others b diff))).2 (List.mem_range.mpr inside)

/-- Checking only enabled resource operations suffices for the full scheduler, including every exit. -/
theorem reduced_refines {w : World R} (typed : Valid issued w) (good : reduced n r fuel w = true)
    (budget : remainingTurns n w ≤ rawFuel) : certify n r rawFuel w = true := by
  induction rawFuel generalizing w fuel with
  | zero =>
    cases done : terminal n r w with
    | true => exact certify_terminal done
    | false =>
      obtain ⟨a,inside,can⟩ := frontier good done
      obtain ⟨next,_,step,_⟩ := after_raw typed good inside
      have := fewer_turns inside can step
      omega
  | succ rawFuel ih =>
    cases done : terminal n r w with
    | true => exact certify_terminal done
    | false =>
      apply certify_turns (frontier good done)
      intro a inside can
      obtain ⟨next,smaller,step,accepted⟩ := after_raw typed good inside
      have less := fewer_turns inside can step
      exact ⟨next,step,ih (valid_turn typed step) accepted (by omega)⟩

private theorem initial_budget (jobs : Transfer.Jobs 1) (id : Nat) :
    remainingTurns jobs.length (Transfer.workers [id] jobs) = jobBudget jobs := by
  unfold remainingTurns jobBudget
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi _
    have inside : i < jobs.length := by simpa using hi
    simp [Transfer.workers,remainingAt,inside]

def check (jobs : Transfer.Jobs 1) := Transfer.checkJobs jobs &&
  reduced jobs.length 0 (jobBudget jobs) (Transfer.workers [0] jobs)

/-- One reduced source certificate grants the original raw-machine guarantee for every fresh ID. -/
theorem check_sound {jobs : Transfer.Jobs 1} (accepted : check jobs = true) (id : Nat) :
    closedAt id jobs = true := by
  rw [check_once id]
  obtain ⟨localOK,good⟩ := Bool.and_eq_true_iff.mp accepted
  exact Bool.and_eq_true_iff.mpr ⟨localOK,reduced_refines
    (Transfer.workers_valid rfl (by simp) localOK) good (Nat.le_of_eq (initial_budget jobs 0))⟩

private theorem terminal_settled {w : World R} (done : terminal n r w = true) :
    settled n r w = true := by
  obtain ⟨jobs,custody⟩ := Bool.and_eq_true_iff.mp done
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,custody⟩
  intro a mem
  have none := List.all_eq_true.mp jobs a mem
  cases pc : w.program a <;> simp_all

private theorem idle_work {w next : World R} (typed : Valid issued w) (idle : action w a = false)
    (ran : tick w (.run a) = .ok next) : SameWork w next := by
  cases can : ready w a with
  | false =>
    rw [not_ready can] at ran
    cases ran
    exact SameWork.refl w
  | true =>
    cases pc : w.program a with
    | none => simp [ready,pc] at can
    | some code =>
      cases code with
      | nil =>
        have clean : w.bags (.task a) = [] := by simpa [pc,accepts] using typed.checked a
        obtain ⟨other,step,same⟩ := empty_exit pc clean
        rw [ran] at step
        cases step
        exact same
      | cons op rest => cases op <;> simp_all [action,ready]

private theorem idle_suffix {w final : World R} (typed : Valid issued w) (idle : choices n w = [])
    (turns : List Nat) (inside : ∀ a ∈ turns, a < n)
    (ran : Concurrent.run w (turns.map Event.run) = .ok final) : SameWork w final := by
  induction turns generalizing w with
  | nil =>
    have eq : w = final := by simpa [Concurrent.run] using ran
    exact eq ▸ SameWork.refl w
  | cons a rest ih =>
    have off : action w a = false := by
      cases act : action w a with
      | false => rfl
      | true =>
        have mem : a ∈ choices n w := List.mem_filter.mpr
          ⟨List.mem_range.mpr (inside a List.mem_cons_self),act⟩
        simp [idle] at mem
    cases step : tick w (.run a) with
    | error => simp [Concurrent.run,step,Except.bind] at ran
    | ok next =>
      have same := idle_work typed off step
      exact same.trans (ih (valid_turn typed step) (by rw [← same_choices same,idle])
        (fun b mem => inside b (List.mem_cons_of_mem _ mem))
        (by simpa [Concurrent.run,step,Except.bind] using ran))

private theorem effect_available {w : World R} (typed : Valid issued w)
    (good : certify n r fuel w = true) (active : settled n r w = false) : (choices n w).isEmpty = false := by
  cases choicesAt : choices n w with
  | cons => rfl
  | nil =>
    obtain ⟨turns,_,inside,final,ran,done⟩ := reaches_terminal good
    have same := idle_suffix typed choicesAt turns inside ran
    have finish := terminal_settled done
    simp [← same_settled same,active] at finish

theorem reference_refines {w : World R} (typed : Valid issued w) (good : certify n r fuel w = true) :
    reduced n r fuel w = true := by
  induction fuel generalizing w with
  | zero => exact terminal_settled good
  | succ fuel ih =>
    cases done : settled n r w with
    | true => simp [reduced,done]
    | false =>
      have active : terminal n r w = false := by
        cases here : terminal n r w with
        | false => rfl
        | true =>
          have impossible := terminal_settled here
          rw [done] at impossible
          cases impossible
      simp only [reduced,done,Bool.false_or,effect_available typed good done,Bool.not_false,
        Bool.true_and,List.all_eq_true]
      intro a mem
      obtain ⟨inside,act⟩ := List.mem_filter.mp mem
      obtain ⟨_,_,_,can⟩ := next_action act
      obtain ⟨next,step,accepted⟩ := certify_choice good active (List.mem_range.mp inside) can
      simp [step,ih (valid_turn typed step) accepted]

/-- The reduced checker admits exactly the same formal groups as the full scheduler search. -/
theorem decision (jobs : Transfer.Jobs 1) (id : Nat) : check jobs = closedAt id jobs := by
  cases cheap : check jobs <;> cases raw : closedAt id jobs <;> try rfl
  · rw [check_once id] at raw
    obtain ⟨localOK,good⟩ := Bool.and_eq_true_iff.mp raw
    have accepted := reference_refines (Transfer.workers_valid rfl (by simp) localOK) good
    simp [check,localOK,accepted] at cheap
  · have impossible := check_sound cheap id
    simp [raw] at impossible

end ClosedJobs

#print axioms ClosedJobs.reduced_refines
#print axioms ClosedJobs.check_sound
#print axioms ClosedJobs.decision
