-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Nested
import ViveProofs.Inference.Bodies.Blocks.Condition

/-! Checking a while loop types its Boolean condition and its
    entire body in an increased loop depth. The continuation
    sees the original bindings and a nonterminal statement. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

private def repeatBody (e : Expr) (xs : Array Stmt) : Solve Bool :=
  condition e >>= fun _ => nested (statements xs) >>= fun _ => pure false

private theorem repeat_eq (e : Expr) (xs : Array Stmt) (lead : Bool) :
    action (.loop e xs) lead = Layer.iteration.region (repeatBody e xs) := by
  simp only [action,Elaboration.statement,repeatBody,condition,expectType,Layer.region,bind_assoc,discard_then,pure_bind]
  rfl

private def repeats (c : Config) (e : Expr) (xs : Array Stmt) :=
  thenFixed (test c.path e) fun _ => dropping (arm c xs) false

theorem loop_iff (c : Config) (e : Expr) (xs : Array Stmt) :
    step c (.loop e xs) = fixed (fun w => repeats c e xs (enterLoop w)) := by
  funext w ⟨t,v⟩ ds
  apply propext
  constructor
  · intro h
    cases h with
    | loop e b => exact ⟨⟨(),_,_,e,⟨⟨_,_,b⟩,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨_,_,_,e,⟨⟨_,_,b⟩,rfl⟩,rfl⟩,rfl⟩
    exact .loop e b

private theorem repeat_body (ctx : Entry allowed q) (head : Term allowed e) (sub : Checked allowed q.env xs) :
    Tracks q (world q) (fixed (repeats (config q) e xs)) (repeatBody e xs) := by
  apply Tracks.follow ctx.context (conditional head ctx.context)
  intro _ z _ next
  have c := ctx.after next
  rw [←stable next.same]
  exact Tracks.dropping c.context (sub.nested c next.same.env) false

theorem loops (ctx : Entry allowed q) (head : Term allowed e) (sub : Checked allowed q.env xs) :
    Tracks q (world q) (step (config q) (.loop e xs)) (action (.loop e xs) lead) := by
  rw [repeat_eq,loop_iff]
  exact iteration ctx.context (repeat_body (ctx.push .iteration) head sub)

end ViveProofs.Inference.Bodies.Blocks
