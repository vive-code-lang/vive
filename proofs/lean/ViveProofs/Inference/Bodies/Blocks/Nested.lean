-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax
import ViveProofs.Inference.Bodies.Blocks.Region

/-! A statement block retains the loop depth in which it
    starts. A nested arm restores its caller's bindings,
    while its obligations constrain the shared types. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Step.depth (h : Step c w s flag z ds) : z.depth = w.depth := by cases h <;> rfl

theorem Block.depth (h : Block c w xs flag z ds) : z.depth = w.depth := by
  induction xs generalizing w ds with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases h with
    | done step => exact step.depth
    | next step tail => exact (ih tail).trans step.depth

def Scoped (spec : Rule World (α × World)) : Rule World α :=
  fun w value ds => ∃ z, spec (enterScope w) (value,z) ds

theorem wrapped {spec : Rule World (α × World)} (same : ∀ w v z ds, spec w (v,z) ds → z.depth = w.depth) :
    Layer.lexical.wrapped spec = fixed (Scoped spec) := by
  funext w ⟨v,z⟩ ds
  have eq (a) (h : spec (enterScope w) (v,a) ds) : Layer.leave .lexical w a = w := by
    have depth : a.depth = w.depth := same (enterScope w) _ _ _ h
    simp [Layer.leave,depth]
  apply propext
  constructor
  · rintro ⟨a,h,e⟩; exact ⟨⟨a,h⟩,e.trans (eq a h)⟩
  · rintro ⟨⟨a,h⟩,e⟩; exact ⟨a,h,e.trans (eq a h).symm⟩

theorem repeating (spec : Rule World α) : Layer.iteration.wrapped (fixed spec) = fixed (fun w => spec (enterLoop w)) := by
  funext w ⟨v,z⟩ ds
  simp [Layer.wrapped,Layer.frame,Layer.enter,Layer.leave,enterLoop,fixed,and_assoc,exists_and_left]

theorem iteration (ctx : Context allowed q)
    (h : Tracks (Layer.iteration.push q) (world (Layer.iteration.push q)) (fixed rule) action_) :
    Tracks q (world q) (fixed (fun w => rule (enterLoop w))) (Layer.iteration.region action_) := by
  have held := Layer.iteration.encases ctx h
  rw [repeating] at held
  exact held

theorem Entry.push (h : Entry allowed q) (l : Layer) : Entry allowed (l.push q) := h.after (l.push_state h.context.ready)

def Checked (allowed : Token → Prop) (env : TypeEnv) (xs : Array Stmt) :=
  ∀ q, Entry allowed q → q.env = env → Tracks q (world q) (block (config q) xs.toList) (statements xs)

abbrev arm (c : Config) (xs : Array Stmt) := Scoped (block c xs.toList)

theorem Checked.nested (h : Checked allowed env xs) (ctx : Entry allowed q) (cfg : q.env = env) :
    Tracks q (world q) (fixed (arm (config q) xs)) (Elaboration.nested (statements xs)) := by
  have b := h _ (ctx.push .lexical) cfg
  have held := Layer.lexical.encases ctx.context b
  rw [wrapped (fun _ _ _ _ h => Block.depth h)] at held
  exact held

end ViveProofs.Inference.Bodies.Blocks
