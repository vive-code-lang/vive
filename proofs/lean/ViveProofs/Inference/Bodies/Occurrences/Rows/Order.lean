-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Principal
import ViveProofs.Inference.Bodies.Occurrences.Rows.Reorder

/-! Permuting a monomorphic worklist preserves full
    checking, the returned signature table, and all
    publication sites by corresponding declaration. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Finalization (Chart visible plan Profile Monomorphic)
open Checking (Scalars)
open Group (EqualMembers)

private noncomputable def choice (s : Schema) (ws : Array Work) (w : Work) : Chart := by
  classical
  exact if h : ∃ r, Chosen s ws w r then h.choose.chart else ⟨fun _ => none,fun _ => none,#[],boolTy⟩

private theorem value (h : Chosen s ws w r) : choice s ws w = r.chart := by
  have any : ∃ r, Chosen s ws w r := ⟨r,h⟩
  unfold choice
  rw [dif_pos any,any.choose_spec.unique h]

def observe (f : CheckedFunction) := (Output.location f,visible f)

private theorem selected (h : Delivered s vs fs) (p : Chosen s vs = Chosen s ws) :
    fs.toList.map observe = vs.toList.map fun w => (Output.source w,choice s ws w) := by
  apply List.ext_getElem
  · simpa using h.1.symm
  intro i hi hj
  have a : i < vs.size := by simpa using hj
  have b : i < fs.size := by simpa using hi
  obtain ⟨e,_,sel,eq⟩ := h.2 i a b
  rw [p] at sel
  simpa [observe,e] using ((value sel).trans eq).symm

def SameReports (a b : CheckedModule) :=
  Output.ofEnv a.types = Output.ofEnv b.types ∧ (a.functions.toList.map observe).Perm (b.functions.toList.map observe)

theorem agree {a b : CheckedModule} {ws vs : Array Work}
    (l : ResultFor s ws ext a) (r : ResultFor s vs etc b) (eq : ws.toList.Perm vs.toList) : SameReports a b := by
  have members : EqualMembers vs ws := fun _ => Array.mem_toList.symm.trans (eq.symm.mem_iff.trans Array.mem_toList)
  constructor
  · have one := (l.types.table _).mpr rfl
    apply (r.types.table _).mp
    unfold EqualMembers at members
    simpa only [Output.Typing,Group.Whole,Array.mem_toList,members] using one
  · rw [selected l.reports rfl,selected r.reports (chosen_same members)]
    exact eq.map _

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
