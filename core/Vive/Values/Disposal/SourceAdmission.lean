-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Check
import Vive.Values.Disposal.Admission

namespace Vive.Values.Disposal

private theorem bind_success {x : Result α} {next : α → Result β} {value : β}
    (result : (x >>= next) = .ok value) : ∃ a, x = .ok a ∧ next a = .ok value := by
  cases x with
  | error e => cases result
  | ok a => exact ⟨a,rfl,result⟩

/-- The exact graph and instance list on which the source checker completed both safety passes. -/
def SafetyImage (raw safe : Checked) (visits : List ProcInstance) : Prop :=
  ∃ sources instances, raw.methodInstances = .ok instances ∧
    (if raw.methods.any (·.2.hasDefault) then
      ∃ origins, AdmissionInstances.prepare raw instances sources = .ok (safe,visits,origins)
    else safe = raw ∧ visits = instances) ∧
    checkDisposal safe visits = .ok () ∧ Parallel.check safe visits = .ok ()

private theorem intern_methods (p : Checked) : (ByteLiterals.intern p).methods = p.methods := by
  unfold ByteLiterals.intern
  split <;> rfl

/-- A source accepted by the ordinary checker has an actual disposal and parallel safety image. -/
theorem checked_safety_image {program : Program} {checked : Checked} (accepted : check program = .ok checked) :
    ∃ safe visits, SafetyImage checked safe visits := by
  unfold check withChecked withCheckedBindings at accepted
  obtain ⟨sources,_,h⟩ := bind_success accepted
  obtain ⟨⟨expanded,workers,authored,residents⟩,_,h⟩ := bind_success h
  obtain ⟨scope,_,h⟩ := bind_success h
  obtain ⟨residentEdits,_,h⟩ := bind_success h
  obtain ⟨bodies,_,h⟩ := bind_success h
  obtain ⟨records,_,h⟩ := bind_success h
  obtain ⟨sourceMethods,_,h⟩ := bind_success h
  cases authored <;> obtain ⟨methods,_,h⟩ := bind_success h
  all_goals
    obtain ⟨withoutErr,_,h⟩ := bind_success h
    obtain ⟨procs,_,h⟩ := bind_success h
    generalize ready : ByteLiterals.intern ({ records, procs, methods, residentEdits } : Checked) = raw at h
    have aligned : raw.methods = methods := by rw [← ready,intern_methods]
    cases use : methods.any (·.2.hasDefault) with
    | false =>
      simp only [use,Bool.false_eq_true,if_false,pure_bind] at h
      obtain ⟨_,_,h⟩ := bind_success h
      obtain ⟨_,_,h⟩ := bind_success h
      obtain ⟨instances,enumerated,h⟩ := bind_success h
      obtain ⟨_,disposed,h⟩ := bind_success h
      obtain ⟨_,parallel,h⟩ := bind_success h
      obtain ⟨_,_,h⟩ := bind_success h
      obtain ⟨_,_,returned⟩ := bind_success h
      have output : raw = checked := Except.ok.inj returned
      subst checked
      exact ⟨raw,instances,bodies.reverse,instances,enumerated,by simp [aligned,use],disposed,parallel⟩
    | true =>
      simp only [use,if_true,pure_bind] at h
      obtain ⟨_,_,h⟩ := bind_success h
      obtain ⟨instances,enumerated,h⟩ := bind_success h
      obtain ⟨⟨safe,visits,origins⟩,prepared,h⟩ := bind_success h
      obtain ⟨_,_,h⟩ := bind_success h
      obtain ⟨_,disposed,h⟩ := bind_success h
      obtain ⟨_,parallel,h⟩ := bind_success h
      obtain ⟨_,_,h⟩ := bind_success h
      obtain ⟨_,_,returned⟩ := bind_success h
      have output : raw = checked := Except.ok.inj returned
      subst checked
      exact ⟨safe,visits,bodies.reverse,instances,enumerated,by simpa [aligned,use] using Exists.intro origins prepared,disposed,parallel⟩

/-- With a method default, the ordinary source checker used the concrete prepared graph. -/
theorem checked_prepared_image {program : Program} {checked : Checked}
    (accepted : check program = .ok checked) (specialized : checked.methods.any (·.2.hasDefault) = true) :
    ∃ sources instances safe visits origins, checked.methodInstances = .ok instances ∧
      AdmissionInstances.prepare checked instances sources = .ok (safe,visits,origins) ∧
      checkDisposal safe visits = .ok () ∧ Parallel.check safe visits = .ok () := by
  obtain ⟨safe,visits,sources,instances,enumerated,route,disposed,parallel⟩ := checked_safety_image accepted
  obtain ⟨origins,prepared⟩ := (by simpa [specialized] using route :
    ∃ origins, AdmissionInstances.prepare checked instances sources = .ok (safe,visits,origins))
  exact ⟨sources,instances,safe,visits,origins,enumerated,prepared,disposed,parallel⟩

private theorem OwnsResource.enables {records : List Record} (owns : OwnsResource records t) :
    records.any (fun r => r.isResource || r.isHostOwned) = true := by
  induction owns with
  | here found mandatory =>
    exact List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some found,by simp [mandatory]⟩
  | next _ _ ih => exact ih

/-- The resource-enabled checker actually completed the restriction pass on its own visit list. -/
theorem SafetyImage.checked_restrictions (image : SafetyImage raw safe visits)
    (enabled : safe.records.any (fun r => r.isResource || r.isHostOwned) = true) :
    ∃ faulty, safe.callRestrictions visits false = .ok faulty := by
  obtain ⟨_,_,_,_,disposed,_⟩ := image
  unfold checkDisposal at disposed
  simp only [enabled,Bool.not_true,Bool.false_eq_true,if_false,pure_bind] at disposed
  obtain ⟨faulty,restrictions,_⟩ := bind_success disposed
  exact ⟨faulty,restrictions⟩

/-- Every selected local disposal in this image excludes a resource along any finite
    ownership path. Selection covers direct drops and values retained across a fault. -/
theorem SafetyImage.local_no_owned_resource (image : SafetyImage raw safe visits)
    (restrictions : safe.callRestrictions visits false = .ok faulty) (declared : proc ∈ safe.procs)
    (scan : proc.filterMapReachable (Analysis.select safe faulty) = .ok sites)
    (selected : chosen ∈ sites) (obligation : t ∈ Analysis.localTypes proc chosen) :
    ¬ OwnsResource safe.records t := by
  intro owns
  obtain ⟨_,_,_,_,disposed,_⟩ := image
  obtain ⟨_,summaries⟩ := checked_summaries owns.enables disposed restrictions
  obtain ⟨_,_,deps,admitted,_⟩ := checked_local_argument summaries declared scan selected obligation
  exact admitted_has_no_owned_resource (Exists.intro deps admitted) owns

/-- On normal source acceptance, the checked graph excludes owned resources at every
    selected drop and retained fault obligation. Resource-bearing graphs have an actual
    restriction result computed on the same procedure visits. -/
theorem checked_source_disposal {program : Program} {checked : Checked}
    (accepted : check program = .ok checked) :
    ∃ safe visits, SafetyImage checked safe visits ∧
      (safe.records.any (fun r => r.isResource || r.isHostOwned) = true →
        ∃ faulty, safe.callRestrictions visits false = .ok faulty) ∧
      ∀ {faulty proc sites chosen t}, safe.callRestrictions visits false = .ok faulty →
        proc ∈ safe.procs → proc.filterMapReachable (Analysis.select safe faulty) = .ok sites →
        chosen ∈ sites → t ∈ Analysis.localTypes proc chosen → ¬ OwnsResource safe.records t := by
  obtain ⟨safe,visits,image⟩ := checked_safety_image accepted
  refine ⟨safe,visits,image,image.checked_restrictions,?_⟩
  intro _ _ _ _ _ restrictions declared scan chosen obligation
  exact image.local_no_owned_resource restrictions declared scan chosen obligation

/-- In a source graph with defaults, an exact override resolves to the same checked
    declaration and unwind rows used by admission, even when found through a generic caller. -/
theorem checked_exact_method_target {program : Program} {checked : Checked}
    (accepted : check program = .ok checked) (specialized : checked.methods.any (·.2.hasDefault) = true)
    (row : checked.methods.lookup callee = some implementations)
    (hit : implementations.targets.lookup (AdmissionInstances.actualTypes bindings types) = some target)
    (found : checked.findProc? target = some proc) :
    ∃ safe visits body, SafetyImage checked safe visits ∧
      checked.selectMethod (ProcInstance.ofCall callee types bindings) = .ok ⟨target,[]⟩ ∧
      safe.findProc? target = some body ∧ body.decl = proc.decl ∧
      body.unwind = proc.unwind ∧ safe.records = checked.records := by
  obtain ⟨safe,visits,image⟩ := checked_safety_image accepted
  have details := image
  obtain ⟨sources,instances,_,route,_,_⟩ := details
  obtain ⟨origins,prepared⟩ := (by simpa [specialized] using route :
    ∃ origins, AdmissionInstances.prepare checked instances sources = .ok (safe,visits,origins))
  obtain ⟨selected,_,body,atName,decl,unwind,records⟩ := prepared_exact_target
    (args := []) (windows := []) (yes := 0) (no := 0) prepared row hit found
  exact ⟨safe,visits,body,image,selected,atName,decl,unwind,records⟩

end Vive.Values.Disposal
