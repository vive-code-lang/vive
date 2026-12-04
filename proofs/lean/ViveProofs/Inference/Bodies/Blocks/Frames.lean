-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Scope

/-! A lexical arm hides the set of names introduced in its
    enclosing scope. A loop increments the transfer depth.
    The solver's frame operations realize these changes. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

inductive Layer where
  | lexical | iteration

def enterScope (w : World) := {w with introduced := fun _ => false}
def enterLoop (w : World) := {w with depth := w.depth+1}

namespace Layer

def enter : Layer → World → World
  | .lexical => enterScope
  | .iteration => enterLoop

def leave : Layer → World → World → World
  | .lexical, base, after => {base with depth := after.depth}
  | .iteration, _, after => {after with depth := after.depth-1}

def push : Layer → Problem → Problem
  | .lexical, q => {q with scope := {}}
  | .iteration, q => {q with inside := q.inside+1}

def pop : Layer → Problem → Problem → Problem
  | .lexical, base, after => {after with scope := base.scope,locals := base.locals}
  | .iteration, base, after => {after with inside := after.inside-1,pending := base.pending}

theorem push_world (l : Layer) (q : Problem) (σ : Assignment) : world (l.push q) σ = l.enter (world q σ) := by
  cases l with
  | iteration => rfl
  | lexical =>
    unfold world enter enterScope push
    congr 1
    funext k; simp

theorem push_state (l : Layer) (ready : Ready q) : Delta q (l.push q) [] := by
  cases l <;> exact quiet ⟨ready.valid,ready.boolean,ready.anchors,ready.bindings⟩ rfl rfl rfl

theorem pushed (l : Layer) (q : Problem) : (l.push q).store = q.store := by cases l <;> rfl
theorem popped (l : Layer) (q z : Problem) : (l.pop q z).store = z.store := by cases l <;> rfl

theorem pop_world (l : Layer) (h : Delta q z cs) (σ : Assignment) :
    world (l.pop q z) σ = l.leave (world q σ) (world z σ) := by
  cases l with
  | iteration => rfl
  | lexical =>
    unfold world leave pop
    simp only [h.same.signatures]
    rfl

theorem pop_state (l : Layer) (init : Ready q) (h : Delta q z cs) : Delta z (l.pop q z) [] := by
  have r := h.ready
  cases l with
  | lexical =>
    have slots := init.bindings
    exact quiet ⟨r.valid,r.boolean,r.anchors,fun n a ok => Nat.lt_of_lt_of_le (slots n a ok) h.size⟩ rfl rfl rfl
  | iteration =>
    have eq : Same z (iteration.pop q z) .block := by unfold Same background pop; simp only [h.same.obligations]; rfl
    exact quiet ⟨r.valid,r.boolean,r.anchors,r.bindings⟩ eq rfl rfl

def region (l : Layer) (act : Solve α) : Solve α := do
  let initial ← get
  modify l.push
  let value ← act
  modify (l.pop initial)
  return value

theorem region_nested (act : Solve α) : lexical.region act = nested act := rfl

end Layer

end ViveProofs.Inference.Bodies.Blocks
