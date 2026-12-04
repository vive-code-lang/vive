-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Principal
import ViveProofs.Inference.Bodies.Setup.Explicit
import ViveProofs.Inference.Bodies.Group.Product

/-! Reordering a group can change its allocated cells and the
    order of checks. The decision and every principal source
    position are invariant under a permutation of declarations. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)
open Group (EqualMembers)

variable {work other : Array Work} {env : TypeEnv} {ts : Headers.Templates} {answer : Answer}

theorem required_iff (s : Headers.Schema) (work : Array Work) :
    Required s work answer a ty ↔ ∀ w, Group.Whole (Environments s answer) s.env none work.toList w → position a w = some ty := by
  constructor
  · intro h w whole
    obtain ⟨input,ds,j⟩ := Group.whole_iff.mp whole
    exact h w ds input j
  · exact fun h w ds input joint => h w (Group.whole_iff.mpr ⟨input,ds,joint⟩)

theorem required_order (same : EqualMembers work other) : Required s work answer = Required s other answer := by
  funext a t
  unfold EqualMembers at same
  simp only [required_iff,Group.Whole,Array.mem_toList,same]

theorem regular (supply : Headers.Supplies work env ts answer)
    (src : Profile (specification work env ts) work answer) (headers : Headers.LegalHeaders work env ext) :
    Group.Regular (Environments (specification work env ts) answer) env none work.toList := by
  obtain ⟨checker,z,ok,load⟩ := (Headers.setup_iff work env ext ts).mpr headers
  have ins := installation (Headers.prepared ok).catalog load
  have ans := answers supply ok load
  have shape := Group.regular (profile ok ins ans src)
  rw [alternatives ok ins ans,environment ok ins,(fresh ok ins).noBinder] at shape
  exact shape

theorem per_body (supply : Headers.Supplies work env ts answer) (src : Profile (specification work env ts) work answer) :
    (∃ rows out, Computes work env ext ts rows out) ↔ Headers.LegalHeaders work env ext ∧
      Group.Uniform (Environments (specification work env ts) answer) env none work.toList := by
  rw [computes_iff supply src]
  exact and_congr_right fun headers => Group.per_body (regular supply src headers)

theorem Profile.reordered (h : Profile s work ans) (eq : work.toList.Perm other.toList) : Profile s other ans := by
  have mem {w} (hit : w ∈ other) : w ∈ work := Array.mem_toList.mp (eq.mem_iff.mpr (Array.mem_toList.mpr hit))
  exact ⟨(eq.map _).nodup_iff.mp h.distinct,h.ordinary,fun w hit => h.headers w (mem hit),fun w hit => h.bodies w (mem hit)⟩

theorem order (supply : Headers.Supplies work env ts answer) (also : Headers.Supplies other env ts answer)
    (src : Profile (specification work env ts) work answer) (eq : work.toList.Perm other.toList)
    (ok : Computes work env ext ts rows z) :
    ∃ entries y, Computes other env ext ts entries y ∧ Headers.readPosition z = Headers.readPosition y := by
  have same : ∀ w, w ∈ work ↔ w ∈ other := fun _ => Array.mem_toList.symm.trans (eq.mem_iff.trans Array.mem_toList)
  have plan := Headers.specification_same (env := env) (ts := ts) src.distinct.unique same
  have after := src.reordered eq
  rw [plan] at after
  obtain ⟨legal,each⟩ := (per_body supply src).mp ⟨_,_,ok⟩
  rw [Group.uniform_order same,plan] at each
  obtain ⟨ys,v,run⟩ := (per_body (ext := ext) also after).mpr ⟨by simpa only [Headers.LegalHeaders,same] using legal,each⟩
  refine ⟨ys,v,run,Headers.read_eq ?_⟩
  intro a t
  change Known z a t ↔ Known v a t
  rw [principal supply src ok,principal also after run,required_order same,plan]

theorem covered_same (same : EqualMembers work other)
    (h : Headers.Guarded.Covered s (declarations work)) : Headers.Guarded.Covered s (declarations other) := by
  obtain ⟨eqs,shape,m,ready_⟩ := h
  have mem := Headers.declarations_same same
  have pool := Headers.Guarded.models_same (s := s) (rules := eqs) mem
  refine ⟨eqs,?_,?_,?_⟩
  · simpa only [Headers.Guarded.Recognized,mem] using shape
  · simpa only [Headers.Guarded.Compatible,pool] using m
  · simpa only [Headers.Guarded.Grounded,mem,pool] using ready_

theorem initial_same (same : EqualMembers work other) : initialAnswer s work = initialAnswer s other := by
  funext a t
  have mem := Headers.declarations_same same
  simp only [initialAnswer,Headers.Guarded.Principal,Headers.AnswerWith,Headers.Allowed,Headers.View,
    Headers.Guarded.Common,Headers.Guarded.Forces,Headers.Guarded.WellTyped,mem]

theorem inferred_order (shape : Headers.Guarded.Covered (specification work env ts) (declarations work))
    (src : Profile (specification work env ts) work (initialAnswer (specification work env ts) work))
    (eq : work.toList.Perm other.toList) (ok : Computes work env ext ts rows z) :
    ∃ entries y, Computes other env ext ts entries y ∧ Headers.readPosition z = Headers.readPosition y := by
  have same : EqualMembers work other := fun _ => Array.mem_toList.symm.trans (eq.mem_iff.trans Array.mem_toList)
  have plan := Headers.specification_same (env := env) (ts := ts) src.distinct.unique same
  have ready_ := covered_same same shape
  rw [plan] at ready_
  have supply : Headers.Supplies other env ts (initialAnswer (specification work env ts) work) := by
    rw [initial_same same,plan]
    exact ready_.supplies
  exact order shape.supplies supply src eq ok

end ViveProofs.Inference.Bodies.Setup
