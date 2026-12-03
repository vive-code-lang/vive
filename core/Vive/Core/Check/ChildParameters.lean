-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.Check.Declared
import Vive.Core.Check.Nominals
import Vive.Core.Check.CallableOrder

/-! Callable headers retain the lowering of exclusive children through
    lexical publication, precision expansion and declaration checking. -/
namespace Vive.Core
open Result ExclusiveSlices

private theorem first (d : Proc) :
    NoChildren d ↔ d.args.head?.all (fun x => (element? x.ty).isNone) := by
  unfold NoChildren children
  cases xs : d.args with
  | nil => simp
  | cons s ss =>
    cases h : element? s.ty <;> simp [h,List.takeWhile]

private theorem bound_regular (done : Admission.bindBodies p checking {} none = .ok bound) :
    ∀ d ∈ bound.source.procs, NoChildren d := by
  obtain ⟨_,locals,accepted⟩ := Admission.bound_records done
  obtain ⟨_,checked⟩ := Check.records_checked accepted
  have absent : findDecl? bound.source.records Record.name "mutslice" = none := by
    cases h : findDecl? bound.source.records Record.name "mutslice" with
    | none => rfl
    | some r =>
      obtain ⟨mem,name⟩ := findDecl?_member h
      have ok := Check.record_checked checked mem
      simp [Check.checkRecord,name,reservedTypeName] at ok
      contradiction
  intro d h
  have mem : d ∈ bound.locals := by simpa [locals] using h
  rw [first]
  cases args : d.args with
  | nil => rfl
  | cons x xs =>
    have t := Check.declaration_type accepted mem (s := x) (by simp [Proc.slots,args])
    change (element? x.ty).isNone = true
    unfold element?
    split
    · rename_i ty eq
      rw [eq] at t
      change Typing.Formed (findDecl? bound.source.records Record.name) _ _ _ at t
      cases t with
      | named known _ _ _ _ _ => rw [absent] at known; contradiction
    · rfl

private theorem declared_regular (rs : List Record) (d : Proc) (good : NoChildren d) :
    NoChildren (Admission.declaredContract rs d) := by
  unfold Admission.declaredContract
  split
  · exact good
  rw [first] at good ⊢
  cases args : d.args <;> simp [Admission.contract,Admission.uses,Slot.resolveUses,args] at *; assumption

theorem Admission.prepared_noChildren (done : Admission.prepareBindings p checking {} none excluded = .ok unit) :
    ∀ d ∈ unit.checked.procs, NoChildren d.decl := by
  have contracts := Admission.prepared_contracts done
  obtain ⟨bound,got,done⟩ := bind_ok done
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases done
  intro v h
  have owned := List.mem_map_of_mem (f := fun q => Admission.contract q.decl) h
  rw [contracts] at owned
  obtain ⟨d,mem,shape⟩ := List.mem_map.mp owned
  change Admission.declaredContract p.records d = Admission.contract v.decl at shape
  change NoChildren (Admission.contract v.decl)
  rw [← shape]
  exact declared_regular p.records d (bound_regular got d mem)

/-- Checking erases the exclusive child form in every callable header. -/
theorem check_noChildren (done : check p = .ok checked) : ∀ d ∈ checked.procs, NoChildren d.decl := by
  obtain ⟨_,ready,rfl⟩ := check_prepared done
  exact Admission.prepared_noChildren ready

end Vive.Core
