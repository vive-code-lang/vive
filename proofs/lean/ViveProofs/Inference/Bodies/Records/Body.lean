-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Step

/-! Consecutive record statements check against the
    outgoing scope of their predecessor. The production
    block requires a terminal return and rejects a
    subsequent unreachable statement. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Tracks config)

private theorem scan_each {xs : List Stmt} (every : ∀ s ∈ xs, Form allowed env s)
    (start : Entry env allowed q) (lead stop : Bool) :
    Tracks q (world q) (resume (config q) xs stop) (Blocks.scan xs lead stop) := by
  induction xs generalizing q lead stop with
  | nil => rw [resume,Blocks.scan]; exact Tracks.pure start.context.basic stop
  | cons s xs ih =>
    cases stop
    · rw [Blocks.continue_]
      have head := every s (.head _)
      refine followed start.context.captures start.context.uniform (head.determines _) (head.action start) ?_
      intro v z cs h uni
      rw [←Blocks.stable h.same]
      exact ih (fun a mem => every a (.tail _ mem)) (start.after h uni) _ v
    · obtain ⟨_,err⟩ := Blocks.unreachable_ (s := s) (lead := lead) xs q
      exact Blocks.failed err (by simp [resume])

theorem checked (forms : Forms allowed env xs) (start : Entry env allowed q) :
    Tracks q (world q) (block (config q) xs.toList) (statements xs top) := by
  rw [Blocks.body]
  exact scan_each (xs := xs.toList) (by simpa [Forms] using forms) start top false

theorem function {w : Work} (form : w.function.body = .statements xs)
    (forms : Forms allowed env xs) (ctx : Entry env allowed q) :
    Tracks q (world q) (Finishes (config q) xs.toList) w.checkBody := by
  rw [Blocks.check_eq form]
  have h := Tracks.sequence (next := Blocks.requireReturn w) (rules := Blocks.stop) ctx.context.captures
    (checked (top := true) forms ctx) (fun d _ _ st => Blocks.checked (ctx.context.basic.after st) d)
  exact h.congr (by
    intro σ out ds
    obtain ⟨⟨⟩,r⟩ := out
    simp [Blocks.sequence,Rule.then,Blocks.stop,Rule.guarded,Rule.value,Finishes,and_assoc])

theorem function_iff {w : Work} (form : w.function.body = .statements xs)
    (forms : Forms allowed env xs) (ctx : Entry env allowed q) (init : FreshBody q) :
    Returns (closeResult w.checkBody q) () ↔
      PrincipalType (Alternatives q (world q)) (Blocks.forget (Finishes (config q) xs.toList)) q.env () :=
  (function form forms ctx).forget.close_result init

end ViveProofs.Inference.Bodies.Records
