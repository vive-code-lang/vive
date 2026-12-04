-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Nested
import ViveProofs.Inference.Bodies.Conversions.Scripts.Result

/-! The condition and loop body both see the increased
    transfer depth. Their suggestions survive when
    the original scope is restored. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (repeatBody repeat_eq enterLoop)

private def repeats (dest : Targets) (c : Config) (e : Expr) (xs : Array Stmt) :=
  join (test dest c.path e boolTy ()) fun _ => dropping (arm dest c xs) false

private theorem loop_iff (e : Expr) (xs : Array Stmt) :
    step dest c (.loop e xs) = retains (fun w => repeats dest c e xs (enterLoop w)) := by
  funext w ⟨⟨t,v⟩,hs⟩ ds
  apply propext
  change Step dest c w _ t v hs ds ↔ _
  constructor
  · intro h
    cases h with
    | loop e b => exact ⟨⟨(),_,_,_,_,⟨rfl,e⟩,⟨⟨_,_,b⟩,rfl⟩,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨_,_,_,_,_,⟨_,e⟩,⟨⟨_,_,b⟩,rfl⟩,rfl,rfl⟩,rfl⟩
    exact .loop e b

private theorem repeat_body (ctx : Entry lang q) (read_ : Reads lang e) (sub : Checked lang q.env xs) :
    Tracks q (world q) (retains (repeats lang.target (config q) e xs)) (repeatBody e xs) := by
  apply Tracks.join ctx.context (conditional read_ ctx.context)
  intro _ z _ next
  have c := ctx.after next
  rw [←stable next]
  exact Tracks.dropping c.context (sub.nested c next.env) false

theorem loops (ctx : Entry lang q) (read_ : Reads lang e) (sub : Checked lang q.env xs) :
    Tracks q (world q) (step lang.target (config q) (.loop e xs)) (action (.loop e xs) lead) := by
  rw [repeat_eq,loop_iff]
  exact iteration ctx.context (repeat_body (ctx.push .iteration) read_ sub)

end ViveProofs.Inference.Bodies.Conversions.Scripts
