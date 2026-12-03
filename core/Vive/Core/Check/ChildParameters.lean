-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.SourceScope.Visibility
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

private theorem float_head (ty : Ty) (v : String) (p : IEEE.Precision) :
    (element? (ty.subst [(v,.fp p)])).isNone = (element? ty).isNone := by
  cases ty <;> simp only [Ty.subst] <;> try rfl
  case var n => simp only [List.lookup]; split <;> rfl
  case named n xs =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      by_cases h : n = "mutslice" <;> cases xs <;> simp [h,element?]

private theorem float_regular (made : Check.floatImplementations scope d = .ok ds)
    (regular : NoChildren d) (hit : q ∈ ds) : NoChildren q := by
  obtain ⟨v,_,made⟩ := bind_ok made
  obtain ⟨body,_,made⟩ := bind_ok made
  cases made
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
  rw [first] at regular ⊢
  cases args : d.args <;> simp [args,float_head] at *; assumption

private theorem assign_regular (linked : ProcedureScope.bind ds stable = .ok scope)
    (good : ∀ d ∈ ds, NoChildren d) : ∀ d ∈ scope.procs, NoChildren d := by
  rw [(ProcedureScope.bind_lexical linked).ordered]
  intro r here
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp here
  rw [ProcedureScope.installed_shape linked h]
  exact good d h

private theorem bound_regular (done : Admission.bindBodies p checking {} none = .ok bound) :
    ∀ d ∈ bound.source.procs, NoChildren d := by
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨⟨_,_,authored,_⟩,lower,done⟩ := bind_ok done
  obtain ⟨scope,start,done⟩ := bind_ok done
  have regular := assign_regular start (lower_noChildren lower)
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨locals,loop,done⟩ := bind_ok done
  have all : ∀ x ∈ locals, NoChildren x := by
    apply forIn_inv loop (fun ds => ∀ d ∈ ds, NoChildren d) (by simp)
    intro d exists_ before after old made
    split at made
    · obtain ⟨_,family,made⟩ := bind_ok made
      obtain ⟨_,iter,made⟩ := bind_ok made
      cases made
      apply forIn_inv iter (fun ds => ∀ d ∈ ds, NoChildren d) old
      intro f mem _ _ prev step
      cases step
      exact List.forall_mem_cons.mpr ⟨float_regular family (regular _ exists_) mem,prev⟩
    · repeat' first | obtain ⟨_,_,made⟩ := bind_ok made | split at made
      all_goals cases made
      all_goals exact List.forall_mem_cons.mpr ⟨regular d exists_,old⟩
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  cases authored <;> (repeat' obtain ⟨_,_,done⟩ := bind_ok done) <;> cases done <;> simpa using all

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
