-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Decision

/-! Private replacement discovery and shared checking
    determine each scalar signature independently of
    declaration order. Restrictions factor by source body. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations LegalHeaders)
open Setup (Known Computes Environments Declared)
open Checking (Accepts Plain Scalars Contracts)
open Declarations (Admissible Compatible)
open Group (EqualMembers)

def Uniform (s : Headers.Schema) (ws : Array Work) := Group.Uniform (Environments s (Declared s)) s.env none ws.toList

private theorem uniform (h : Declarations.Conservative s ws ans) :
    Group.Uniform (Environments s ans) s.env none ws.toList ↔ Uniform s ws := by
  have same : Group.Whole (Environments s ans) s.env none ws.toList =
      Group.Whole (Environments s (Declared s)) s.env none ws.toList := h.typing
  simp only [Uniform,Group.Uniform,same]

variable {work other : Array Work} {env : TypeEnv} {ts : Headers.Templates}
variable (src : Plain (specification work env ts) work r) (copy : Scalars env) (views : AnnotatedViews work)
include src copy views

private theorem factors (legal : LegalHeaders work env ext) (policy : Contracts (specification work env ts) work)
    (valid : Compatible (specification work env ts) work) :
    Admissible (specification work env ts) work ↔ Uniform (specification work env ts) work := by
  obtain ⟨c,z,prep,load⟩ := (Headers.setup_iff work env ext ts).mpr legal
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have basis := conservative prep src load
  have p := profile prep src load copy views valid policy
  have shape := Group.regular (Setup.profile prep ins rfl p)
  rw [Setup.alternatives prep ins rfl,Setup.environment prep ins,(Setup.fresh prep ins).noBinder] at shape
  rw [←basis.decision,←uniform basis]
  exact Group.per_body shape

theorem per_body : (∃ rows out, Computes work env ext ts rows out) ↔
    LegalHeaders work env ext ∧ Contracts (specification work env ts) work ∧ Uniform (specification work env ts) work := by
  rw [decision src copy views]
  constructor
  · rintro ⟨leg,pol,valid⟩
    exact ⟨leg,pol,(factors src copy views leg pol valid.compatible).mp valid⟩
  · rintro ⟨leg,pol,⟨w,h,j⟩⟩
    exact ⟨leg,pol,(factors src copy views leg pol (Declarations.compatible_iff.mpr ⟨w,h⟩)).mpr ⟨w,h,j⟩⟩

omit src copy views in
theorem permuted {s : Headers.Schema} (p : Plain s work r) (perm : work.toList.Perm other.toList) : Plain s other r := by
  have m {a} (hit : a ∈ other) : a ∈ work := Array.mem_toList.mp (perm.mem_iff.mpr (Array.mem_toList.mpr hit))
  exact ⟨⟨(perm.map _).nodup_iff.mp p.1.distinct,p.1.written,fun a h => p.1.body a (m h)⟩,fun a h => p.2 a (perm.mem_iff.mpr h)⟩

omit src copy views in
private theorem same_policy (members : EqualMembers work other) : Contracts s work ↔ Contracts s other := by
  have eq : Declarations.Required s work = Declarations.Required s other := Setup.required_order members
  unfold EqualMembers at members
  simp only [Contracts,Checking.Policies,eq,members]

theorem order (perm : work.toList.Perm other.toList) (ok : Computes work env ext ts rows z) :
    ∃ entries y, Computes other env ext ts entries y ∧ Headers.readPosition z = Headers.readPosition y := by
  have mem : ∀ w, w ∈ work ↔ w ∈ other := fun _ => Array.mem_toList.symm.trans (perm.mem_iff.trans Array.mem_toList)
  have plan := Headers.specification_same (env := env) (ts := ts) src.1.distinct.unique mem
  have other_ := permuted src perm
  rw [plan] at other_
  have mode : AnnotatedViews other := fun w hit => views w ((mem w).mpr hit)
  obtain ⟨leg,pol,u⟩ := (per_body src copy views).mp ⟨_,_,ok⟩
  unfold Uniform at u
  rw [same_policy mem,plan] at pol
  rw [Group.uniform_order mem,plan] at u
  obtain ⟨ys,v,run⟩ := (per_body (ext := ext) other_ copy mode).mpr ⟨by simpa only [LegalHeaders,mem] using leg,pol,u⟩
  refine ⟨ys,v,run,Headers.read_eq ?_⟩
  intro a t
  change Known z a t ↔ Known v a t
  rw [Checking.position src ok,Checking.position other_ run,Declarations.Required,Setup.required_order mem,plan]
  rfl

end ViveProofs.Inference.Bodies.Replacements
