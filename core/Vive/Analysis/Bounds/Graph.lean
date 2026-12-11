-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Bounds.Primitive
import Vive.Analysis.CallEffects
import Vive.System.Primitive

/-! Local heap effects shared by access bounds, cursor relations and load
forwarding. Each edge keeps its own effect even if both labels coincide. -/
namespace Vive.Analysis.Bounds

open Model.Optimization System Language

private abbrev Block := Standard.Ctx × Statement

inductive Effect where
  | unchanged
  | system (op : Op) (ok : Bool)
  | frame (writes : List Nat) (observed : Option Fact := none)
  | unknown

/-- Both call exits restore the caller's suffix. Forks and linked primitives
may change any tracked row. -/
def Effect.permits : Effect → State → State → Prop
  | .unchanged, x, y => y = x
  | .system op b, x, y => ∃ env, exec op x env = some (b, y)
  | .frame writes observed, x, y => CallEffects.Preserves writes x y ∧ ∀ fact ∈ observed, fact.holds y
  | .unknown, _, _ => True

private def outgoing (block : Block) : List (Nat × Effect) :=
  match block.2 with
  | .jump target => [(target, .unchanged)]
  | .branch yes no => [(yes, .unchanged), (no, .unchanged)]
  | .prim (.inl (.system op)) yes no =>
    match checkOp op block.1.1.1 with
    | some arms =>
      ((arms.1.map fun _ => (yes, .system op true)).toList ++
       (arms.2.map fun _ => (no, .system op false)).toList)
    | none => []
  | .call cut _ yes no => [(yes, .frame (List.range cut.1.1)), (no, .frame (List.range cut.1.1))]
  | .prim _ yes no | .fork _ _ _ yes no => [(yes, .unknown), (no, .unknown)]
  | .tail _ | .ret _ => []

abbrev Graph := FlowGraph Effect

def graph (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Graph := f.blocks.toArray.map outgoing

private theorem system_outcome (ctx : Standard.Ctx) (checked : checkOp op ctx.1.1 = some arms)
    (rep : Rep territory ctx.1.1 x) (ran : exec op x env = some (b, y)) :
    (pick (yes,no) b, Effect.system op b) ∈ outgoing (ctx, .prim (.inl (.system op)) yes no) := by
  obtain ⟨b',y',u,raw,arm,_⟩ := primitive_sound rep op env checked
  cases Option.some.inj (ran.symm.trans raw)
  cases b <;> simp [pick] at arm <;> simp [outgoing, checked, arm, pick]

abbrev Step (graph : Graph) := FlowGraph.Step graph Effect.permits

/-- A raw execution from a represented block state follows an edge in the
analysis, even when the same label receives success and failure outcomes. -/
theorem system_step {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (atPC : f.blocks[pc]? = some (ctx, .prim (.inl (.system op)) yes no))
    (checked : checkOp op ctx.1.1 = some arms) (rep : Rep territory ctx.1.1 x)
    (ran : exec op x env = some (b, y)) : Step (graph f) pc x (pick (yes,no) b) y := by
  refine ⟨.system op b, ?_, env, ran⟩
  simpa [graph, Array.getElem?_map, atPC] using system_outcome ctx checked rep ran (yes := yes) (no := no)

/-- The callee can return arbitrary words and owners in its assigned prefix.
Its exit representation preserves the number of rows, so each caller row is
restored at its original index on either return arm. -/
theorem call_step {f : Proc Standard.Ctx Standard.Op Standard.Cut} {tk : Publish.Ticket bits}
    (atPC : f.blocks[pc]? = some (ctx, .call cut callee yes no))
    (split : (Standard.runtime cap tk).split cut x = some (args,frame))
    (joined : (Standard.runtime cap tk).join cut returned frame = some y)
    (enter : Rep d t args.1.1) (leave : Rep d u returned.1.1) :
    Step (graph f) pc x.1.1 (pick (yes,no) b) y.1.1 := by
  refine ⟨.frame (List.range cut.1.1), ?_, (CallEffects.fromCall
    (checkedCall (callee := callee) (yes := yes) (no := no) (b := b) split joined enter leave)).frame, by simp⟩
  cases b <;> simp [graph, Array.getElem?_map, atPC, outgoing, pick]

def access : Statement → Option (Nat × Arg)
  | .prim (.inl (.system (.load _ s i))) .. | .prim (.inl (.system (.store s i _))) .. => some (s, i)
  | _ => none

end Vive.Analysis.Bounds
