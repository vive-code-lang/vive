-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Sums

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

theorem factsAt_sound (c : Context) (pc : Nat) (w : Word) :
    Ensures (Accurate c) (Covers (Reads (At c pc) w)) (factsAt c pc w) := by
  unfold factsAt
  apply (wordFacts_sound c w).then_
  intro f good
  cases w <;> try exact Ensures.pure_ good
  exact Ensures.pure_ (fun _ h => atSite_sound (good _ h.1) h.2)

def Decides (c : Context) (pc : Nat) (cmp : Cmp) (a b : Word) (answer : Option Bool) :=
  ∀ take x y, answer = some take → Reads (At c pc) a x → Reads (At c pc) b y →
    Tracks c a b x y → cmp.eval x y = take

private theorem nothing : Ensures inv (Decides c pc cmp a b) (pure none) :=
  Ensures.pure_ (by intro _ _ _ h; cases h)

theorem comparisonAt_sound (c : Context) (pc : Nat) (cmp : Cmp) (a b : Word) :
    Ensures (Accurate c) (Decides c pc cmp a b) (comparisonAt c pc cmp a b) := by
  unfold comparisonAt
  apply (factsAt_sound c pc a).then_
  intro f left
  apply (factsAt_sound c pc b).then_
  intro g right
  dsimp only
  simp only [pure_bind]
  split
  · rename_i answer hit
    apply Ensures.pure_
    intro _ x y eq lx ry _
    cases eq
    exact comparison (left x lx) (right y ry) hit
  split
  · rename_i fit found
    split
    · rename_i add
      apply (wordFacts_sound c fit.left).then_
      intro u a_
      apply (wordFacts_sound c fit.right).then_
      intro v b_
      split
      · rename_i ok
        apply Ensures.pure_
        intro take x y eq _ _ origin
        cases eq
        exact noWrap_sound origin found add a_ b_ ok
      · exact nothing
    · exact nothing
  · exact nothing

end ViveProofs.Optimization.WordFacts
