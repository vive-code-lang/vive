-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.Guarded
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.Declared

/-! The original scalar checks inspect aligned worker and source lists.
    Linked leaves enter through the rechecked image path. -/
namespace Vive.Core
open Result

namespace ScalarInputs

def Direct (p : Checked) := (p.methods.preparesInstances || p.needsLogicalInstances) = false

def Scanned (p : Checked) := ∃ sources, p.procs.length = sources.length ∧
  checkCalls p sources = .ok () ∧ checkRequiredReadOnly p = .ok ()

end ScalarInputs

theorem Admission.scanned (prepared : prepareBindings p mode {} none except = .ok unit)
    (done : checkBindings p mode finish {} none except = .ok res)
    (plain : ScalarInputs.Direct unit.checked) : ScalarInputs.Scanned unit.checked := by
  unfold checkBindings at done
  obtain ⟨u,start,done⟩ := bind_ok done
  cases Except.ok.inj (start.symm.trans prepared)
  unfold ScalarInputs.Direct at plain
  simp only [plain, Bool.false_eq_true,if_false] at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,calls,done⟩ := bind_ok done
  obtain ⟨_,positions,_⟩ := bind_ok done
  have len := congrArg List.length (prepared_names prepared)
  exact ⟨unit.sources,by simpa using len,calls,positions⟩

theorem check_scanned (ok : check raw = .ok p) (plain : ScalarInputs.Direct p) : ScalarInputs.Scanned p := by
  obtain ⟨_,ready,rfl⟩ := check_prepared ok
  unfold check withChecked withCheckedBindings at ok
  exact Admission.scanned ready ok plain

theorem KeyLower.ConcreteImage.recheck_scanned {img : KeyLower.ConcreteImage}
    (ok : img.recheck = .ok p) (plain : ScalarInputs.Direct p) : ScalarInputs.Scanned p := by
  obtain ⟨_,ready,rfl⟩ := img.recheck_prepared ok
  exact Admission.scanned ready ok plain

private theorem not_linked (admit : Check.checkDecl p d false = .ok ()) : d.nativeLeaf ≠ some (.linked w) := by
  intro leaf
  unfold Check.checkDecl at admit
  simp only [leaf,if_true,Bool.false_eq_true,if_false] at admit
  repeat' obtain ⟨_,_,admit⟩ := bind_ok admit
  contradiction

private theorem originalDecl {o : Admission.Origin} (admit : o.Produces original_ mode except p) (mem : q ∈ p.procs) :
    ∃ d, Check.checkDecl o.source d mode = .ok () ∧ d.nativeLeaf = q.decl.nativeLeaf ∧
      d.params = q.decl.params ∧ d.isMethod = q.decl.isMethod := by
  have h : Admission.contract q.decl ∈ p.procs.map (fun d => Admission.contract d.decl) :=
    List.mem_map.mpr ⟨q,mem,rfl⟩
  rw [admit.contracts] at h
  obtain ⟨d,src,eq⟩ := List.mem_map.mp h
  refine ⟨d,(Check.local_decl (Check.declaration_local admit.declarations src)).1,?_⟩
  unfold Admission.declaredContract at eq
  split at eq <;>
    exact ⟨by have h := congrArg Proc.nativeLeaf eq; exact h,
      by have h := congrArg Proc.params eq; exact h,by have h := congrArg Proc.isMethod eq; exact h⟩

theorem Admission.Origin.Produces.unlinked {o : Admission.Origin} (admit : o.Produces original_ false except p)
    (mem : q ∈ p.procs) : q.decl.nativeLeaf ≠ some (.linked w) := by
  obtain ⟨_,known,leaf,_⟩ := originalDecl admit mem
  rw [←leaf]
  exact not_linked known

theorem Admission.Origin.Produces.concrete_body {o : Admission.Origin} (admit : o.Produces original_ mode except p)
    (mem : q ∈ p.procs) (leaf : q.decl.nativeLeaf = none) (mono : q.decl.params = []) : q.decl.isMethod = false := by
  obtain ⟨d,known,h,ps,method⟩ := originalDecl admit mem
  cases eq : q.decl.isMethod
  · rfl
  have got := Check.method_parameter known (h.trans leaf) (method.trans eq)
  simp [ps,mono] at got

end Vive.Core

