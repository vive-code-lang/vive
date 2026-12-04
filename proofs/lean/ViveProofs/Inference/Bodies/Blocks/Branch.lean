-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Branches

/-! Checking a conditional contributes the Boolean test's
    requirements and those of both lexical arms. The branchPair
    transfers exactly when both arms transfer. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def branchPair (e : Expr) (ys ns : Array Stmt) := branches e.site #[ys,ns].attach (fun x => statements x.val)
private def ruleOf (c : Config) (e : Expr) (ys ns : Array Stmt) :=
  thenFixed (test c.path e) fun _ => Arms.rule (arm c) [ys,ns] true

theorem branch_method (e : Expr) (ys ns : Array Stmt) (lead : Bool) :
    action (.branch e ys ns) lead = (condition e >>= fun _ => branchPair e ys ns) := by
  simp only [action,Elaboration.statement,condition,expectType,bind_assoc,pure_bind,bind_pure,discard_then]
  rfl

theorem branch_iff (e : Expr) (ys ns : Array Stmt) : step c (.branch e ys ns) = fixed (ruleOf c e ys ns) := by
  funext w ⟨flag,z⟩ ds
  apply propext
  constructor
  · intro h
    cases h with
    | branch test_ yes no =>
      exact ⟨⟨(),_,_,test_,⟨_,_,_,⟨_,yes⟩,⟨_,_,[],⟨_,no⟩,⟨rfl,rfl⟩,by simp⟩,rfl⟩,List.append_assoc ..⟩,rfl⟩
  · rintro ⟨⟨_,_,_,test_,⟨_,_,_,⟨_,y⟩,⟨_,_,_,⟨_,n⟩,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,eq⟩
    change z = w at eq; subst z
    rw [List.append_nil,←List.append_assoc]
    exact .branch test_ y n

private theorem both {e : Expr} (ctx : Entry allowed q) (y : Checked allowed q.env ys) (n : Checked allowed q.env ns) :
    Tracks q (world q) (fixed (Arms.rule (arm (config q)) [ys,ns] true)) (branchPair e ys ns) := by
  let arms := #[ys,ns]
  let spec := arm (config q) ∘ (Subtype.val : {x // x ∈ arms} → Array Stmt)
  have h : Arms.Ready allowed (config q) (fun x => statements x.val) spec arms.attach.toList := by
    intro ⟨a,p⟩ _ z init eq
    have member : a = ys ∨ a = ns := by simpa [arms] using p
    have chk : Checked allowed q.env a := member.elim (fun e => e.symm ▸ y) (fun e => e.symm ▸ n)
    change Tracks z _ (fixed (arm (config q) a)) _
    rw [←eq]
    exact chk.nested init (congrArg Config.env eq)
  have result := Arms.branches_spec (site := e.site) h ctx
  rw [show Arms.rule spec arms.attach.toList true = _ from Arms.map ..] at result
  have body : arms.attach.toList.map Subtype.val = [ys,ns] := by simp [arms]
  rw [body] at result
  exact result

theorem chooses (ctx : Entry allowed q) (head : Term allowed e) (y : Checked allowed q.env ys) (n : Checked allowed q.env ns) :
    Tracks q (world q) (step (config q) (.branch e ys ns)) (action (.branch e ys ns) lead) := by
  rw [branch_method,branch_iff]
  apply Tracks.follow ctx.context (conditional head ctx.context)
  intro _ z _ next_
  rw [←stable next_.same]
  exact both (ctx.after next_) (next_.same.env.symm ▸ y) (next_.same.env.symm ▸ n)

end ViveProofs.Inference.Bodies.Blocks
