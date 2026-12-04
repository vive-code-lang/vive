-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Sequence
import ViveProofs.Inference.Bodies.Conversions.Groups.Sequence

/-! The row annotations of the shared reader split the
    operand demand list at each procedure boundary.
    This records the position of a source report within
    the joint constraint trace. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Occurrences.Rows (annotation_eq Labels)
open ViveProofs.Effects.Generation (Sequence)

inductive Recorded (rule : Work → Inferred → List Demand → Prop) : List Work → List Inferred → List Demand → Prop
  | nil : Recorded rule [] [] []
  | cons (head : rule w row xs) (tail : Recorded rule ws rs ys) : Recorded rule (w::ws) (row::rs) (xs ++ ys)

theorem sequence (read_ : Sequence infer ws q rs z) (ctx : Groups.Entry lang q) (shape : Checking.Shapes lang.allowed q ws)
    (names : Labels q ws) : ∃ cs, Moves q z cs .group ∧ ∀ σ, Model z.store σ →
      Recorded (Occurrences.Rows.annotation lang.target q σ) ws rs (demands σ cs) := by
  induction read_ with
  | nil => exact ⟨[],erased (Change.quiet ctx.inputs.ready rfl rfl rfl).group,fun _ _ => .nil⟩
  | cons run rest ih =>
    have form := (shape _ (.head _)).supported run
    have issued := Groups.procedure ctx form
    unfold Parser.Reads at run
    rw [run] at issued
    obtain ⟨xs,_,h⟩ := issued
    obtain ⟨ys,move,next⟩ := ih (ctx.after h.move) (shape.next run) (fun w m => (names w (.tail _ m)).after h.move.signatures)
    refine ⟨xs ++ ys,h.move.then move,?_⟩
    intro σ m
    rw [annotation_eq h.move.signatures] at next
    have claim := Occurrences.Rows.annotated ctx form (names _ (.head _)) run h.move.checks (move.models m)
    simpa [demands] using Recorded.cons claim (next σ m)

theorem recorded {ws : Array Work} {rs : Array Inferred} (create : Parser.Reads (ws.mapM infer) q rs z)
    (ctx : Groups.Entry lang q) (shape : Checking.Shapes lang.allowed q ws.toList) (names : Labels q ws.toList)
    (m : Model z.store σ) (checks : z.constraints.toList = q.constraints.toList ++ cs) :
    Recorded (Occurrences.Rows.annotation lang.target q σ) ws.toList rs.toList (demands σ cs) := by
  obtain ⟨xs,h,all⟩ := sequence (Sequence.array create) ctx shape names
  cases List.append_cancel_left (h.checks.symm.trans checks)
  exact all σ m

end ViveProofs.Inference.Bodies.Conversions.Annotations
