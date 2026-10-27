import Vive.Values.WordInputs
import Vive.Values.OwnerReturns

namespace Vive.Values.ScalarInputs
open Reference

private theorem parents_plain (parents : List (Nat × ByteView)) (s : Slots)
    (outside : ∀ pair ∈ parents, pair.1 ≠ j) : (restoreParents parents s)[j]? = s[j]? := by
  induction parents generalizing s with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,view⟩ := p
    have different : i ≠ j := outside (i,view) (by simp)
    change (restoreParents tail (s.set! i (some (.byteView view))))[j]? = _
    rw [ih _ (fun p h => outside p (List.mem_cons_of_mem _ h))]
    simp [Array.set!_eq_setIfInBounds,different]

private theorem entry_plain (done : prepareCall s args windows = .ok (some (actual,parents)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (pair : (i,j) ∈ args.zipIdx) :
    (entrySlots proc actual)[j]? = some s[i]! ∧ ∀ p ∈ parents, p.1 ≠ j := by
  obtain ⟨same,outside⟩ := prepare_plain done plain
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  have inside := (List.getElem?_eq_some_iff.mp atArg).1
  refine ⟨?_,outside⟩
  rw [entrySlots,Array.getElem?_append_left (by simpa [prepare_size done] using inside),
    same,List.getElem?_toArray,List.getElem?_map,atArg]
  rfl

private theorem folded_slot (s returned : Slots) (pairs : List (Nat × Nat)) (inside : i < s.size)
    (starts : s[i]? = some value ∨ ∃ j, (i,j) ∈ pairs)
    (same : ∀ j, (i,j) ∈ pairs → returned[j]! = value) :
    (pairs.foldl (fun (s : Slots) (a,k) => s.set! a returned[k]!) s)[i]? = some value := by
  induction pairs generalizing s with
  | nil => simpa using starts
  | cons p rest ih =>
    obtain ⟨a,k⟩ := p
    apply ih (s.set! a returned[k]!) (by simpa [Array.set!_eq_setIfInBounds] using inside) ?_
      (fun j h => same j (List.mem_cons_of_mem _ h))
    by_cases hit : i = a
    · subst a
      left
      simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,same k (by simp)]
    · rcases starts with initial | ⟨j,member⟩
      · left
        simpa [Array.set!_eq_setIfInBounds,Ne.symm hit] using initial
      · right
        exact ⟨j,(List.mem_cons.mp member).resolve_left (by simp [hit])⟩

theorem restoreArgs_preserves_slot (s returned : Slots) (args : List Nat)
    (same : ∀ j, (i,j) ∈ args.zipIdx → returned[j]! = s[i]!) :
    (restoreArgs (moveArgs s args) args returned)[i]? = s[i]? := by
  by_cases passed : i ∈ args
  · by_cases inside : i < s.size
    · rw [Array.getElem?_eq_getElem inside,← getElem!_pos s i inside]
      apply folded_slot _ _ _ (by simpa [moveArgs_size] using inside) _ same
      right
      obtain ⟨j,atArg⟩ := List.mem_iff_getElem?.mp passed
      exact ⟨j,List.mem_zipIdx_iff_getElem?.mpr atArg⟩
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt inside),Array.getElem?_eq_none]
      simpa [restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt inside
  · exact Range.call_other s returned args i passed

private theorem permitted_at {proc : CheckedProc} {pc : Nat} (all : proc.code.all (permits formals i) = true)
    (atPC : proc.code[pc]? = some instr) : permits formals i instr = true := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
  simpa [same] using Array.all_eq_true.mp all pc bound

private theorem plan_slot (closed : formals.all (validates p formals) = true)
    (path : History p policy proc start pc s) :
    ∀ i, proc.code.all (permits formals i) = true → s[i]? = start[i]? := by
  induction path with
  | entry => intro _ _; rfl
  | jump _ _ prior | windowRefused _ _ _ prior => exact prior
  | @op proc start pc s op yes no m out _ atPC raw prior =>
    intro i row
    have permitted := permitted_at row atPC
    have kept : untouched i op = true := by cases op <;> first | exact permitted | contradiction
    obtain ⟨changed,known,outside⟩ := WordInputs.untouched_on_edge kept _
    exact (Range.reference_writes raw known i outside).trans (prior i row)
  | @call proc start pc s name types args windows yes no values parents callee ret returned ok
      _ atPC prepared found _ _ prior child =>
    intro i row
    apply Eq.trans _ (prior i row)
    apply restoreArgs_preserves_slot
    intro j pair
    have passed := List.all_eq_true.mp (permitted_at row atPC) (i,j) pair
    have both : formals.contains (name,j) = true ∧ windows.any (·.position == j) = false := by
      simpa using passed
    have allowed := List.all_eq_true.mp closed (name,j) (List.contains_iff_mem.mp both.1)
    have calleeRow : eligible callee j = true ∧ callee.code.all (permits formals j) = true := by
      simpa [validates,found] using allowed
    have plain : ∀ w ∈ windows, w.position ≠ j := by
      intro w member equal
      have present : windows.any (·.position == j) = true :=
        List.any_eq_true.mpr ⟨w,member,by simp [equal]⟩
      rw [both.2] at present
      contradiction
    obtain ⟨initial,outside⟩ := entry_plain (proc := callee) prepared plain pair
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,parents_plain _ _ outside,
      child j calleeRow.2,initial]
    rfl

/-- Literal and repeated actuals retain their value and occupancy at every
    reference-machine visit, including calls that return on the error edge. -/
theorem preserves_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (accepted : preserves p proc i = true) (path : History p policy proc start pc s) :
    s[i]? = start[i]? := by
  have named := List.find?_some (p := fun q : CheckedProc => q.decl.name == name) found
  have resolved : proc.decl.name = name := beq_iff_eq.mp named
  subst name
  rcases Bool.or_eq_true_iff.mp accepted with leaf | forwarded
  · exact WordInputs.readOnly_reference_slot leaf path.toRaw
  · let formals := forwardingPlan p (proc.decl.name,i)
    change (formals.contains (proc.decl.name,i) && formals.all (validates p formals)) = true at forwarded
    obtain ⟨member,closed⟩ := Bool.and_eq_true_iff.mp forwarded
    have allowed := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp member)
    have row : eligible proc i = true ∧ proc.code.all (permits formals i) = true := by
      simpa [validates,found] using allowed
    exact plan_slot closed path i row.2

end Vive.Values.ScalarInputs
