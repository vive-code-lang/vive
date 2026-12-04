-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.World

/-! Projecting away the accumulated defaults gives
    the ordinary equality solver. This projection
    preserves the lexical context and all type cells. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def erase (q : Problem) := {q with defaults := #[]}

abbrev Moves (q z : Problem) (cs : Checks) (phase := Phase.expression) := Change (erase q) (erase z) cs phase

theorem erased (c : Change q z cs phase) : Moves q z cs phase := by
  have r := c.ready
  exact ⟨⟨r.valid,r.boolean,r.anchors,r.bindings⟩,congrArg erase c.same,c.size,c.checks,c.bounded,c.preserves⟩

theorem Moves.ready (h : Moves q z cs phase) : Ready z :=
  let r := Change.ready h; ⟨r.valid,r.boolean,r.anchors,r.bindings⟩

theorem Moves.then (h : Moves q z xs phase) (k : Moves z v ys phase) : Moves q v (xs ++ ys) phase := Change.then h k

theorem Moves.context (h : Moves q z cs phase) (ctx : Context allowed q) : Context allowed z := by
  have r := ctx.ready
  have s : Context allowed (erase q) := ⟨⟨r.valid,r.boolean,r.anchors,r.bindings⟩,ctx.allocated,ctx.calls⟩
  have v := s.after h
  exact ⟨h.ready,v.allocated,v.calls⟩

theorem Moves.world (h : Moves q z cs) : Bodies.world z = Bodies.world q := by
  have eq := same_world h.same
  exact eq

theorem Moves.env (h : Moves q z cs phase) : z.env = q.env := h.same.env
theorem Moves.path (h : Moves q z cs (.within level)) : z.path = q.path := h.same.path
theorem Moves.size (h : Moves q z cs phase) : q.store.size ≤ z.store.size := by have p := Change.size h; exact p
theorem Moves.models (h : Moves q z cs phase) (m : Model z.store σ) : Model q.store σ := h.preserves _ m
theorem Moves.signatures (h : Moves q z cs phase) : z.signatures = q.signatures := h.same.signatures
theorem Moves.checks (h : Moves q z cs phase) : z.constraints.toList = q.constraints.toList ++ cs := by have p := Change.checks h; exact p

end ViveProofs.Inference.Bodies.Conversions
