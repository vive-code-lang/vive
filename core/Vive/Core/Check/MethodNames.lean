-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Methods.Names
import Vive.Core.Check.Provenance
import Vive.Core.ExclusiveSlices.Names

/-! Keys of the implementation table after policy and method resolution. -/
namespace Vive.Core
open Result

private theorem distinct_subset {f : α → β} {all selected : List α}
    (pool : (all.map f).Nodup) (unique : selected.Nodup) (sub : selected ⊆ all) :
    (selected.map f).Nodup := by
  induction selected with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    refine List.nodup_cons.mpr ⟨?_,ih nd fun _ h => sub (.tail _ h)⟩
    intro h
    obtain ⟨y,m,eq⟩ := List.mem_map.mp h
    have same := ProcedureScope.distinct_images pool (sub (.tail _ m)) (sub (.head _)) eq
    exact fresh (same ▸ m)

namespace Admission

theorem lowerSlices_expanded (h : lowerSlices mode p [] {} memo = .ok (q,ws,some src,edits)) :
    ExclusiveSlices.lower p [] [] ((memo.map (·.package)).getD "")
      (templates := (memo.map (·.templateFiles)).getD {}) = .ok (q,ws,some src,edits) := by
  cases mode
  · exact h
  · cases Except.ok.inj h

/-- With a local program, the names in each method table are distinct.
    The checked table uses the primary workers after split lowering. -/
theorem bound_methodNames (done : bindBodies p concrete {} memo = .ok bound) :
    bound.sourceMethods.Unique ∧ bound.methods.Unique := by
  unfold bindBodies at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨⟨raw,workers,authored,residents⟩,lowered,done⟩ := bind_ok done
  obtain ⟨scope,lex,done⟩ := bind_ok done
  obtain ⟨final,deps,done⟩ := bind_ok done
  change Except.ok scope = Except.ok final at deps
  cases Except.ok.inj deps
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨initial,linked,done⟩ := bind_ok done
  have names := (ProcedureScope.bind_wellNamed lex).unique
  have empty : MethodTable.Unique [] := .nil
  cases authored with
  | none =>
    simp only [pure_bind] at done
    cases Except.ok.inj done
    have known := Methods.link_unique linked names empty
    exact ⟨known,known⟩
  | some authored =>
    obtain ⟨methods,converted,done⟩ := bind_ok done
    obtain ⟨orig,known,sub⟩ := ExclusiveSlices.lower_names (lowerSlices_expanded lowered) lex
    have unique := Methods.link_unique linked known.unique empty
    have within := Methods.link_names linked orig
    have renamed := ExclusiveSlices.Authored.linkMethods_keys converted
    have checked : methods.Unique := by
      unfold MethodTable.Unique
      rw [renamed]
      exact distinct_subset (List.Nodup.sublist sub names) unique within
    cases Except.ok.inj done
    exact ⟨unique,checked⟩

theorem prepared_methodNames (done : prepareBindings p concrete {} memo excluded = .ok unit) :
    unit.sourceMethods.Unique ∧ unit.checked.methods.Unique := by
  obtain ⟨bound,ready,done⟩ := bind_ok done
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases Except.ok.inj done
  simp only [Methods.inherit_methods,ByteLiterals.intern_methods]
  exact bound_methodNames ready

end Admission

theorem check_methodNames (h : check p = .ok q) : q.methods.Unique := by
  obtain ⟨_,accepted,rfl⟩ := check_prepared h
  exact (Admission.prepared_methodNames accepted).2

theorem KeyLower.ConcreteImage.recheck_methodNames (img : KeyLower.ConcreteImage) (h : img.recheck = .ok q) :
    q.methods.Unique := by
  obtain ⟨_,accepted,rfl⟩ := img.recheck_prepared h
  exact (Admission.prepared_methodNames accepted).2

end Vive.Core
