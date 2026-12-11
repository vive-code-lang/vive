-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Roles.Clones
import Vive.Core.Check.Declared
import Vive.Core.KeyLower.Rechecked

namespace ViveProofs.Packages.Resolution.Roles
open Vive.Core

open Result Admission KeyLower

def Role (d : Proc) := d.isMethod → d.nativeLeaf = none ∧ d.floatFamily = false

private theorem raw (input : Concrete d) : Role d := by
  intro h
  refine ⟨?_,input.2⟩
  cases e : d.nativeLeaf <;> try rfl
  rw [input.1 (by simp [e])] at h
  contradiction

private theorem stage (input : Role d) (h : StagedResults.expand d = .ok r) : Role r := by
  simp only [StagedResults.expand,pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h;exact input

private theorem value (input : Role d) (h : ValueInputs.expand d = .ok r) : Role r := by
  obtain ⟨s,expanded,h⟩ := bind_ok h
  have form := stage input expanded
  simp only [pure_bind] at h
  split at h
  · cases h;exact form
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
  cases h;exact form

private theorem expanded (input : Role d) (made : expandInput true d = .ok r) : Role r := by
  simp only [expandInput,initialFrame,↓reduceIte] at made
  split at made
  · split at made
    · cases made;exact input
    · cases made
      simp [Role,MapSpec.elaborate,MapSpec.procedure,Id.run]
  have done := Check.atSource_ok made
  unfold ValueInputs.recheck at done
  split at done <;> first | exact stage input done | exact value input done

private theorem injected (src : Declared p) (trace : ScopeTrace p true {} none b) (member : d ∈ trace.localScope.procs) :
    Role d := by
  rw [(ProcedureScope.bind_lexical trace.bind).ordered] at member
  obtain ⟨v,hit,rfl⟩ := List.mem_map.mp member
  rw [ProcedureScope.installed_shape trace.bind hit]
  change Role v
  rw [trace.rechecked.1] at hit
  obtain ⟨prior,seen,how⟩ := Check.parallel_origin trace.providers v hit
  cases how with
  | forward _ _ _ _ fmt _ _ _ _ native => exact fun _ => ⟨native,fmt⟩
  | body eq =>
    rw [eq]
    obtain ⟨source,inside,ok⟩ := mapM_produced trace.expand seen
    have actual := expanded (raw (src source inside)) ok
    exact actual

theorem methods_absent (src : Declared p) (types : KeyLower.Headers p)
    (bound_ : bindBodies p true {} none = .ok b) : ∀ d ∈ b.sourceScope.procs, d.isMethod = false := by
  obtain ⟨tr⟩ := scope_trace bound_
  have exact_ : b.sourceScope = tr.localScope := by
    rw [tr.source,tr.rechecked.2]
    exact (Except.ok.inj tr.attach).symm
  rw [exact_]
  intro d member
  by_cases method : d.isMethod
  · obtain ⟨native,fmt⟩ := injected src tr member method
    obtain ⟨v,m,agrees⟩ := tr.published d member (.inl fmt)
    have typ := KeyLower.bound_params types bound_ v m
    have decl := (bound_records bound_).2
    have mem : v ∈ b.locals := by simpa [decl.1] using m
    have valid := (Check.local_decl (Check.declaration_local decl.2 mem)).1
    have foreign : v.nativeLeaf = none := by rw [agrees];exact native
    have role_ : v.isMethod := by rw [agrees];exact method
    have needs := Check.method_parameter valid foreign role_
    rw [typ] at needs; contradiction
  · exact Bool.eq_false_iff.mpr method

end ViveProofs.Packages.Resolution.Roles
