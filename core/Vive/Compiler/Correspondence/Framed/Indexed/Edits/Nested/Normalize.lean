-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Outcome

/-! A physical coordinate can use an earlier equivalent register.
    Identify each argument by its original value while following the
    region, then recover the written path for the return theorem. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference
open Workers (Shape Hop)

def renameHop (f : Arg → Arg) : Hop → Hop
  | .field n i => .field n i
  | .cell k sparse => .cell (f k) sparse

def Plan.normal (a : Plan) (facts : Frame.Homes.Facts) :=
  let f := Frame.Homes.original facts
  {a with key := f a.key, tail := a.tail.map (renameHop f)}

theorem rename (shape : Shape rs ty path leaf) : Shape rs ty (path.map (renameHop f)) leaf := by
  induction shape with
  | leaf => exact .leaf
  | array _ ih => exact .array ih
  | buffer _ ih => exact .buffer ih
  | slots _ ih => exact .slots ih
  | field prod pick _ ih => exact .field prod pick ih

theorem Declared.normal (d : Declared w p q arg a) :
    Shape p.graph.records (a.normal facts).ty (a.normal facts).path (a.normal facts).leaf :=
  rename (f:=Frame.Homes.original facts) d.selected.shape

variable {policy : RunPolicy}

theorem Initial.ordinals (h : Initial a g policy s m x) (known : Frame.Homes.Holds facts s) :
    (a.normal facts).ordinals x = a.ordinals x := by
  have same : Hop.position x.numbers ∘ renameHop (Frame.Homes.original facts) = Hop.position x.numbers := by
    funext hop
    cases hop
    · rfl
    · simp [renameHop,Hop.position,h.origin known]
  change ((a.path.map (renameHop (Frame.Homes.original facts))).map _) = a.path.map _
  rw [List.map_map,same]

theorem Initial.permits (h : Initial a g policy s m x) (known : Frame.Homes.Holds facts s) :
    (a.normal facts).permits x = a.permits x := by
  simp [Plan.permits,Plan.buffered,Workers.Input.within,Plan.normal,h.origin known]

theorem Initial.normal (h : Initial a g policy s m x) (known : Frame.Homes.Holds facts s) :
    Outcome (a.normal facts) x ok next old = Outcome a x ok next old := by
  simp only [Outcome,h.ordinals known,h.permits known]

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
