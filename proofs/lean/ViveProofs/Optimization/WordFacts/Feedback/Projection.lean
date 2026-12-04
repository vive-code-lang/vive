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

theorem analyze (p : CheckedProc) (formals : Array (Option UInt64)) :
    Valid (contextOf p formals) (BitDemand.analyze p formals) := by
  unfold BitDemand.analyze
  dsimp only
  split
  · exact (projection _ _ _ (solve _ _ _ _ .empty)).2
  · exact vacant


private theorem record (h : Ensures (Accurate c) (fun v : BitDemand.Observation => Valid c v.plan) run) :
    Valid c (run.run' {}).plan := (h _ .empty).2

theorem observe (p : CheckedProc) (formals : Array (Option UInt64)) (ins : BitDemand.Inputs)
    (exits : BitDemand.Exits) (wide : Bool) : Valid (contextOf p formals) (BitDemand.observe p formals ins exits wide).plan := by
  unfold BitDemand.observe
  dsimp only
  apply record
  apply (solve _ _ _).andThen
  intro d
  apply (array ?_).andThen
  · intro calls
    cases wide
    · exact Ensures.pure_ vacant
    · apply (projection _ _).then_
      intro plan holds
      exact Ensures.pure_ holds
  · intro site xs
    dsimp only
    repeat' first | exact (fun _ h => h) | split

end ViveProofs.Optimization.WordFacts.Feedback
