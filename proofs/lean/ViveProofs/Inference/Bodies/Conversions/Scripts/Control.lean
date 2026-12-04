-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Nested
import ViveProofs.Inference.Bodies.Conversions.Scripts.Arms
import ViveProofs.Inference.Bodies.Conversions.Scripts.Result

/-! A conditional checks its test and both arms.
    Transfer and availability of the surrounding
    scope match the independent source rule. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (branchPair branch_method)

private def ruleOf (dest : Targets) (c : Config) (e : Expr) (ys ns : Array Stmt) :=
  join (test dest c.path e boolTy ()) fun _ => visits (arm dest c) [ys,ns] true

private theorem branch_iff (e : Expr) (ys ns : Array Stmt) :
    step dest c (.branch e ys ns) = retains (ruleOf dest c e ys ns) := by
  funext w ⟨⟨flag,z⟩,hs⟩ ds
  apply propext
  change Step dest c w _ flag z hs ds ↔ _
  constructor
  · intro h
    cases h with
    | branch t_ y n =>
      exact ⟨⟨(),_,_,_,_,⟨rfl,t_⟩,
        ⟨_,_,_,_,_,⟨_,y⟩,⟨_,_,[],_,[],⟨_,n⟩,⟨⟨rfl,rfl⟩,rfl⟩,by simp,by simp⟩,rfl,rfl⟩,
        List.append_assoc ..,List.append_assoc ..⟩,rfl⟩
  · rintro ⟨⟨_,_,_,_,_,⟨_,test_⟩,⟨_,_,_,_,_,⟨_,y⟩,⟨_,_,_,_,_,⟨_,n⟩,⟨⟨rfl,rfl⟩,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,w_eq⟩
    change z = w at w_eq
    subst z
    simpa [List.append_assoc] using Step.branch test_ y n

private theorem both {e : Expr} (ctx : Entry lang q) (y : Checked lang q.env ys) (n : Checked lang q.env ns) :
    Tracks q (world q) (retains (visits (arm lang.target (config q)) [ys,ns] true)) (branchPair e ys ns) := by
  let arms := #[ys,ns]
  let spec := arm lang.target (config q) ∘ (Subtype.val : {x // x ∈ arms} → Array Stmt)
  have h : CheckedArms lang (config q) (fun x => statements x.val) spec arms.attach.toList := by
    intro ⟨a,p⟩ _ z init eq
    have member : a = ys ∨ a = ns := by simpa [arms] using p
    have chk : Checked lang q.env a := member.elim (fun e => e.symm ▸ y) (fun e => e.symm ▸ n)
    change Tracks z _ (retains (arm lang.target (config q) a)) _
    rw [←eq]
    exact chk.nested init (congrArg Config.env eq)
  have result := branches_spec (site := e.site) h ctx
  rw [show visits spec arms.attach.toList true = _ from visits_map ..] at result
  have body : arms.attach.toList.map Subtype.val = [ys,ns] := by simp [arms]
  rw [body] at result
  exact result

theorem chooses (ctx : Entry lang q) (head : Reads lang e) (y : Checked lang q.env ys) (n : Checked lang q.env ns) :
    Tracks q (world q) (step lang.target (config q) (.branch e ys ns)) (action (.branch e ys ns) lead) := by
  rw [branch_method,branch_iff]
  apply Tracks.join ctx.context (conditional head ctx.context)
  intro _ z _ next_
  rw [←stable next_]
  exact both (ctx.after next_) (next_.env.symm ▸ y) (next_.env.symm ▸ n)

end ViveProofs.Inference.Bodies.Conversions.Scripts
