-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Principal
import ViveProofs.Inference.Bodies.Occurrences.Rows.Reorder
import ViveProofs.Inference.Bodies.Occurrences.Rows.Views

/-! Permuting a monomorphic worklist preserves full
    checking, the returned signature table, and all
    publication sites by corresponding declaration. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Finalization (Chart visible plan Profile Monomorphic)
open Checking (Scalars)
open Group (EqualMembers)

theorem agree {a b : CheckedModule} {ws vs : Array Work}
    (l : ResultFor s ws ext a) (r : ResultFor s vs etc b) (eq : ws.toList.Perm vs.toList) : SameReports a b := by
  have members : EqualMembers vs ws := fun _ => Array.mem_toList.symm.trans (eq.symm.mem_iff.trans Array.mem_toList)
  constructor
  · have one := (l.types.table _).mpr rfl
    apply (r.types.table _).mp
    unfold EqualMembers at members
    simpa only [Output.Typing,Group.Whole,Array.mem_toList,members] using one
  · exact Rules.permutes (s := ordinary s ws) (t := ordinary s vs) eq (chosen_same members) l.reports r.reports

theorem permutes (first : Finalization.Profile src env r) (other : Monomorphic units)
    (scalar : Scalars env) (views : ViewInputs (workList src) r) (perm : (workList src).toList.Perm (workList units).toList)
    (ok : checkPrepared src env ext pub = .ok out) :
    ∃ m, checkPrepared units env ext pub = .ok m ∧ SameReports out m := by
  have eq : EqualMembers (workList src) (workList units) := fun _ => Array.mem_toList.symm.trans (perm.mem_iff.trans Array.mem_toList)
  have same_ : plan src env = plan units env := Headers.specification_same first.2.distinct.unique eq
  have form_ : Finalization.Profile units env r := ⟨other,same_ ▸ (Replacements.permuted first.2.plain perm).1⟩
  have view_ : ViewInputs (workList units) r := fun b w hit => views b w ((eq w).mpr hit)
  have left := verified first ok
  have keys := accepted_same first.2.plain scalar views perm left.accepted
  obtain ⟨m,ready⟩ := (prepare_iff (pub := pub) form_ scalar view_).mpr keys
  have right := verified form_ ready
  rw [same_] at left
  exact ⟨m,ready,agree left right perm⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
