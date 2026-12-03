-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check

/-! Provenance of the records used to check a declaration. The source
    may expand procedures, generated workers and imports. Its record
    declarations enter the ordinary checker in their original order. -/

namespace Vive.Core

open Result

private theorem parallel_records (done : Check.parallelProviders p headers = .ok q) : q.records = p.records := by
  have rule : Ensures (fun q => q.records = p.records) (Check.parallelProviders p headers) := by
    simp only [Check.parallelProviders, pure_bind]
    split
    · split <;> simp only [ensures_bind, ensures_pure] <;> intros <;> trivial
    · simp [ensures_pure]
  unfold Ensures at rule
  exact rule _ done

private theorem lower_records (done : ExclusiveSlices.lower p hs external name retain = .ok result) :
    result.1.records = p.records := by
  have rule : Ensures (fun x => x.1.records = p.records) (ExclusiveSlices.lower p hs external name retain) := by
    simp only [ExclusiveSlices.lower, pure_bind]
    split <;> simp only [ensures_bind, ensures_pure] <;> intros <;> trivial
  unfold Ensures at rule
  exact rule _ done

theorem Methods.inherit_records : (Methods.inheritPromises p).records = p.records := by
  unfold Methods.inheritPromises
  split <;> try rfl
  simp only [pure_bind]
  split <;> rfl

theorem ByteLiterals.intern_records : (ByteLiterals.intern p).records = p.records := by
  unfold ByteLiterals.intern
  split <;> rfl

namespace Admission

/-- The linked input keeps the original records and appends exactly
    the imported procedure signatures to its local declarations. -/
theorem bound_records (done : bindBodies p recheck imports memo = .ok bound) :
    bound.source.records = p.records ∧ bound.source.procs = bound.locals ++ imports.members.map Member.signature ∧
      Check.checkDeclarations bound.source (some bound.locals) recheck = .ok bound.records := by
  unfold bindBodies at done
  obtain ⟨sources, _, done⟩ := bind_ok done
  obtain ⟨parallel, hParallel, done⟩ := bind_ok done
  obtain ⟨⟨input, workers, authored, residents⟩, hLower, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨locals, _, done⟩ := bind_ok done
  obtain ⟨records, declared, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  have split_ : input.records = parallel.records := by
    cases recheck
    · exact lower_records hLower
    · cases Except.ok.inj hLower; rfl
  have same := split_.trans (parallel_records hParallel)
  cases authored <;> try simp only [pure_bind] at done
  case' some => obtain ⟨_,_,done⟩ := bind_ok done
  all_goals
    cases Except.ok.inj done
    exact ⟨same,rfl,declared⟩

/-- Recover the exact program and local batch processed by admission,
    including archive contributions if the caller supplied them. -/
theorem prepared_batch (done : prepareBindings p recheck imports memo excluded = .ok unit) :
    ∃ source locals scope procs methods edits records,
      source.records = p.records ∧ source.procs = unit.sources ∧
      source.procs = locals ++ imports.members.map Member.signature ∧
      Check.checkDeclarations source (some locals) recheck = .ok records ∧
      (prepareBodies source locals scope methods imports).check locals memo excluded = .ok (procs,unit.rows) ∧
      unit.checked = Methods.inheritPromises (ByteLiterals.intern {
        records, procs := procs ++ imports.members.map Member.checked, methods, residentEdits := edits }) := by
  obtain ⟨bound,ready,ok⟩ := bind_ok done
  obtain ⟨same,inputs,declared⟩ := bound_records ready
  obtain ⟨⟨procs,rows⟩,run,finish⟩ := bind_ok ok
  cases Except.ok.inj finish
  exact ⟨bound.source,bound.locals,bound.calls,procs,bound.methods,_,bound.records,same,rfl,inputs,declared,run,rfl⟩

theorem prepared_records (done : prepareBindings p recheck imports memo excluded = .ok unit) :
    ∃ source locals, source.records = p.records ∧ source.procs = unit.sources ∧
      Check.checkDeclarations source (some locals) recheck = .ok unit.checked.records := by
  obtain ⟨source,locals,_,_,_,_,records,same,src,_,declared,_,image⟩ := prepared_batch done
  exact ⟨source,locals,same,src,by rw [image,Methods.inherit_records,ByteLiterals.intern_records]; exact declared⟩

/-- Final validation calls its consumer with the graph of the same
    prepared unit. Requirements are projected back to its source scope. -/
theorem prepared_schedule
    (accepted : checkBindings p rechecking finish imports memo excludes = .ok result) :
    ∃ unit req, prepareBindings p rechecking imports memo excludes = .ok unit ∧
      Capabilities.check unit.checked = .ok () ∧
      finish unit.sourceScope unit.sourceMethods unit.checked (fun () => unit.project req)
        unit.rows unit.slices = result := by
  unfold checkBindings at accepted
  obtain ⟨unit, done, rest⟩ := bind_ok accepted
  cases route : unit.checked.methods.preparesInstances || unit.checked.needsLogicalInstances
  all_goals
    simp only [route, Bool.false_eq_true, if_false, if_true, pure_bind] at rest
    repeat' obtain ⟨_, grant, rest⟩ := bind_ok rest
    exact ⟨unit, _, done, grant, Except.ok.inj rest⟩

theorem prepared_output
    (accepted : checkBindings p rechecking finish imports memo excludes = .ok result) :
    ∃ unit req, prepareBindings p rechecking imports memo excludes = .ok unit ∧
      finish unit.sourceScope unit.sourceMethods unit.checked (fun () => unit.project req)
        unit.rows unit.slices = result := by
  obtain ⟨unit,req,done,_,eq⟩ := prepared_schedule accepted
  exact ⟨unit,req,done,eq⟩

theorem records_perm (done : prepareBindings p recheck imports memo excluded = .ok unit) :
    unit.checked.records.Perm p.records := by
  obtain ⟨_, _, input, _, declared⟩ := prepared_records done
  rw [← input]
  exact Check.declaration_records declared

end Admission

theorem check_prepared (done : check program = .ok checked) :
    ∃ unit, Admission.prepareBindings program false {} none {} = .ok unit ∧ unit.checked = checked := by
  unfold check withChecked withCheckedBindings at done
  obtain ⟨unit, _, read, same⟩ := Admission.prepared_output done
  exact ⟨unit, read, same⟩

theorem KeyLower.ConcreteImage.recheck_prepared (image : KeyLower.ConcreteImage) (done : image.recheck = .ok checked) :
    ∃ unit, Admission.prepareBindings image.program true {} none image.excludedFaults = .ok unit ∧
      unit.checked = checked := by
  obtain ⟨unit, _, read, same⟩ := Admission.prepared_output done
  exact ⟨unit, read, same⟩

/-- Source checking preserves every nominal record and its exact fields. -/
theorem check_records (done : check program = .ok checked) : checked.records.Perm program.records := by
  obtain ⟨_, read, rfl⟩ := check_prepared done
  exact Admission.records_perm read

/-- Concrete rechecking preserves every nominal record of its input image. -/
theorem KeyLower.ConcreteImage.recheck_records {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) : checked.records.Perm image.program.records := by
  obtain ⟨_, read, rfl⟩ := image.recheck_prepared done
  exact Admission.records_perm read

end Vive.Core
