-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Nested

/-! Counting introduces an immutable index at the type of
    its endpoint. The index is in scope for the body;
    finalization restores the original loop depth and names. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def countScope (w : World) (n : String) (ty : Ty) := install (enterScope (enterLoop w)) n ty true

def indexBody (n : Token) (xs : Array Stmt) (v : Var) := Elaboration.bind n v true >>= fun _ => statements xs

private def placed (cfg : Config) (n : Token) (xs : Array Stmt) : Rule (World × Ty) (Bool × World) :=
  fun g out ds => g.1.introduced n.text = false ∧ block cfg xs.toList (install g.1 n.text g.2 true) out ds

private theorem bodyWithIndex (ctx : Entry allowed q) (lt : v < q.store.size) (checked : Checked allowed q.env xs) :
    Tracks q (against q v) (placed (config q) n xs) (indexBody n xs v) := by
  have first := introduce n true false ctx.context lt
  have h := Tracks.sequence (next := fun _ => statements xs) (rules := fun _ => block (config q) xs.toList)
    ((basis allowed).captureType ctx.context lt) first (by
      intro _ z _ step_
      rw [←stable step_.same]
      exact checked z (ctx.after step_) step_.same.env)
  exact h.congr (by simp [sequence,Rule.then,introduces,placed,against,Basis.withType,basis,and_assoc])

private def wrappedBody (cfg : Config) (n : Token) (xs : Array Stmt) : Rule (World × Ty) (Bool × World) :=
  fun g out ds => (∃ z, Block cfg (countScope g.1 n.text g.2) xs.toList out.1 z ds) ∧ out.2 = g.1

private theorem wrap (cfg : Config) (n : Token) (xs : Array Stmt) :
    Layer.iteration.carrying (Layer.lexical.carrying (placed cfg n xs)) = wrappedBody cfg n xs := by
  funext ⟨w,ty⟩ out ds
  have depth (z) (h : Block cfg (countScope w n.text ty) xs.toList out.1 z ds) : z.depth = w.depth+1 := h.depth
  apply propext
  change (∃ v, (∃ z, (false = false ∧ Block cfg (countScope w n.text ty) _ out.1 z ds) ∧
      v = Layer.leave .lexical (enterLoop w) z) ∧ out.2 = Layer.leave .iteration w v) ↔ _
  constructor
  · rintro ⟨_,⟨z,⟨_,h⟩,rfl⟩,eq⟩
    refine ⟨⟨z,h⟩,?_⟩
    simpa [Layer.leave,enterLoop,depth z h] using eq
  · rintro ⟨⟨z,h⟩,eq⟩
    refine ⟨_,⟨z,⟨rfl,h⟩,rfl⟩,?_⟩
    simpa [Layer.leave,enterLoop,depth z h] using eq

def repeatIndex (n : Token) (xs : Array Stmt) (v : Var) :=
  Layer.iteration.region (nested (indexBody n xs v)) >>= fun _ => pure false

def counted (cfg : Config) (n : Token) (xs : Array Stmt) : Rule (World × Ty) (Bool × World) :=
  fun g out ds => (∃ b z, Block cfg (countScope g.1 n.text g.2) xs.toList b z ds) ∧ out = (false,g.1)

theorem count_body (ctx : Entry allowed q) (lt : v < q.store.size) (checked : Checked allowed q.env xs) :
    Tracks q (against q v) (counted (config q) n xs) (repeatIndex n xs v) := by
  have enter := ctx.push .iteration
  have body := bodyWithIndex (n := n) (enter.push .lexical) lt checked
  have a := Layer.lexical.carries enter.context lt body
  have two := Layer.iteration.carries ctx.context lt a
  rw [wrap] at two
  have h := Tracks.sequence (next := fun _ => pure false) (rules := fun _ => Rule.value (false,·))
    ((basis allowed).captureType ctx.context lt) two (fun _ _ _ step_ => Tracks.pure (ctx.context.after step_) false)
  exact h.congr (by
    intro σ out ds
    constructor
    · rintro ⟨⟨b,v⟩,_,_,⟨⟨z,h⟩,rfl⟩,⟨eq,rfl⟩,rfl⟩
      rw [List.append_nil]
      exact ⟨⟨b,z,h⟩,eq⟩
    · rintro ⟨⟨b,z,h⟩,eq⟩
      exact ⟨(b,world q σ),ds,[],⟨⟨z,h⟩,rfl⟩,⟨eq,rfl⟩,by simp⟩)

end ViveProofs.Inference.Bodies.Blocks
