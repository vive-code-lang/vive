-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Target

/-! A write requires an existing local whose binding is
    mutable. The replacement has the same type as the local
    and introduces no new name or parameter type. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Assign

private def lookupRule (n : Token) : Rule World Ty := fun w => Rule.local n.text w.locals
private def mutable_ (n : Token) (g : World × Ty) := g.1.indices n.text = false
private def ruleOf (c : Config) (n : Token) (e : Expr) := (lookupRule n).then (Rule.guarded (mutable_ n) (checked c n e))

theorem assign_iff (n : Token) (e : Expr) : step c (.assign n e) = fixed (ruleOf c n e) := by
  funext w ⟨flag,z⟩ ds
  apply propext
  constructor
  · intro h
    cases h with
    | assignment slot free val => exact ⟨⟨_,[],_,⟨slot,rfl⟩,⟨free,_,val,rfl,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨_,_,_,⟨slot,rfl⟩,⟨free,_,val,rfl,rfl⟩,rfl⟩,eq⟩
    change z = w at eq; subst z
    exact .assignment slot free val

private theorem assigns (h : Term allowed e) (ctx : Context allowed q) (nr : NoRecords q.env) :
    Defines (unchanged Bool) q (world q) (ruleOf (config q) n e) (action (.assign n e) lead q) := by
  rw [assign_eq]
  have fst : Defines localRead q (world q) (lookupRule n) (lookup n q) :=
    (lookup_defines ctx.ready n).congr fun _ _ _ => Iff.rfl
  refine Defines.bind_run (next := replace n e) ctx.captures fst ?_
  intro l z _ ok next_
  have loc := destination ctx.ready ok
  have index (σ) : (world q σ).indices n.text = l.countIndex := by simp [world,loc]
  cases idx : l.countIndex with
  | true =>
    have e_ : ∃ msg, replace n e l z = .error msg z := by simp [replace,idx]; exact ⟨_,rfl⟩
    obtain ⟨_,err⟩ := e_
    rw [err]
    intro σ t ds _ typed
    simpa [mutable_,extended,index,idx] using typed.1
  | false =>
    simp only [replace,idx,Bool.false_eq_true,↓reduceIte,pure_bind]
    have rhs := source_spec (n := n) (l := l) h (ctx.after next_.state) (next_.state.same.env.symm ▸ nr) next_.result
    rw [stable next_.state.same] at rhs
    exact rhs.congr (by simp [Rule.guarded,mutable_,extended,localRead,index,idx,against,same_world next_.state.same])

theorem statement (h : Term allowed e) (ctx : Context allowed q) (nr : NoRecords q.env) :
    Tracks q (world q) (step (config q) (.assign n e)) (action (.assign n e) lead) := by
  rw [assign_iff]
  exact fixed_world ctx (assigns h ctx nr)

end Assign

end ViveProofs.Inference.Bodies.Blocks
