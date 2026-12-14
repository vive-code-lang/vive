-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Feedback.Cache

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

def Valid (c : Context) (p : BitDemand.Plan) := Table c p.decisions

theorem vacant : Valid c {} := by simp [Valid,Table]

theorem projection (c : Context) (d : BitDemand.Demand) :
    Ensures (Accurate c) (Valid c) (BitDemand.projection c d) := by
  unfold BitDemand.projection
  dsimp only
  rw [bind_pure,Std.Range.forIn'_eq_forIn'_range']
  apply iterate
  · exact vacant
  intro pc mem out valid
  dsimp only
  repeat' first | exact Ensures.pure_ valid | split
  rename_i y n _ cmp a b eq
  apply (comparisonAt_sound _ _ _ _ _).then_
  intro flag justified
  cases flag with
  | none => exact Ensures.pure_ valid
  | some take =>
    apply Ensures.pure_
    apply Table.put valid
    refine ⟨cmp,a,b,y,n,?_,justified⟩
    rw [Array.getElem?_eq_getElem]
    exact congrArg some eq

theorem observe (p : CheckedProc) (formals : Array (Option UInt64)) (ins : BitDemand.Inputs)
    (exits : BitDemand.Exits) (wide : Bool) : Valid (contextOf p formals) (BitDemand.observe p formals ins exits wide).plan := by
  cases wide
  · exact vacant
  · exact (projection _ _ _ (solve _ _ _ _ .empty)).2

theorem analyze (p : CheckedProc) (formals : Array (Option UInt64)) :
    Valid (contextOf p formals) (BitDemand.analyze p formals) :=
  observe p formals {} (fun _ _ => all) (BitDemand.hasWide p)

end ViveProofs.Optimization.WordFacts.Feedback
