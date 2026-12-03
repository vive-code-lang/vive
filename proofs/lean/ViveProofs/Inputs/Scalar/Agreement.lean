-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Decision
import ViveProofs.Inputs.Restriction

/-! Changing roots outside the forwarding closure cannot affect
    the decision for a shared formal. -/
namespace ViveProofs.Inputs
open Vive.Core Scalar

theorem Same.symm (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩

theorem Agreement.symm (h : Agreement p q) : Agreement q p :=
  ⟨h.target,h.source,h.right,h.left,fun _ _ _ a b => (h.body _ _ _ b a).symm⟩

theorem Agreement.flow (h : Agreement g t) (begin_ : Shared g t k.1) (m : Flow g k j) :
    Flow t k j ∧ Shared g t j.1 := by
  induction m with
  | root => exact ⟨.root,begin_⟩
  | @pass n i q next _ read sent ih =>
    obtain ⟨r,get⟩ := Option.isSome_iff_exists.mp ih.2.2
    have same := (h.body _ _ _ read get).2
    have later : Sends r i next := by unfold Sends; rw [←same]; exact sent
    obtain ⟨a,b,c,y,z,ins,_⟩ := sent
    have site : Calls q next.1 := ⟨a,b,c,y,z,ins⟩
    exact ⟨.pass ih.1 get later,h.left _ _ read _ site,h.right _ _ get _ (by unfold Calls; rw [←same]; exact site)⟩

theorem Same.scalar (m : Same q r) : ScalarInputs.eligible q i = ScalarInputs.eligible r i := by
  simp only [ScalarInputs.eligible,m.1]

theorem Same.check (m : Same q r) : Check mode q i (fun _ => True) ↔ Check mode r i (fun _ => True) := by
  simp only [Check,Scalar.Body,m.1,m.2,m.scalar]

private theorem permission (h : Agreement g t) (begin_ : Shared g t k.1) (lg : g.methods = []) (rt : t.methods = [])
    (e : Authorized g mode k) : Authorized t mode k := by
  intro j m
  obtain ⟨seen,now⟩ := h.symm.flow ⟨begin_.2,begin_.1⟩ ((Traversal.flow rt).mp m)
  obtain ⟨q,r,valid⟩ := e _ ((Traversal.flow lg).mpr seen)
  obtain ⟨y,read⟩ := Option.isSome_iff_exists.mp now.1
  exact ⟨y,read,(h.body _ _ _ r read).check.mp valid⟩

structure Uniform (g : Checked) : Prop where
  simple : g.methods = []
  bounded : Bounded g
  opaque_ : Opaque g

theorem Agreement.decision (h : Agreement g t) (old : Uniform g) (new : Uniform t)
    (a : g.findProc? n = some q) (b : t.findProc? n = some r) :
    ScalarInputs.acceptsReadOnly g q i = ScalarInputs.acceptsReadOnly t r i := by
  have ok : Shared g t n := ⟨by rw [a]; rfl,by rw [b]; rfl⟩
  have body := h.body _ _ _ a b
  have rq := (h.source.find.mp a).2
  have rt := (h.target.find.mp b).2
  have auth mode : Authorized g mode (n,i) ↔ Authorized t mode (n,i) :=
    ⟨permission h ok old.simple new.simple,permission h.symm ⟨ok.2,ok.1⟩ new.simple old.simple⟩
  have quick : Direct g q i ↔ Direct t r i := by
    simp only [Direct,ScalarInputs.specializations,old.simple,new.simple,body.1,body.2,body.scalar]
  apply Bool.eq_iff_iff.mpr
  rw [permitted old.simple old.bounded old.opaque_,permitted new.simple new.bounded new.opaque_]
  simp only [Permitted,Decision,body.1,quick,rt,auth]

end ViveProofs.Inputs
