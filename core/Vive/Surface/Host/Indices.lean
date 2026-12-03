-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Host.Path
import Vive.Core.Result

namespace Vive.Surface.Host

/-- Every index operand retained by host path resolution is smaller than
    the original projection. -/
def SmallerIndices (e : Expr) (p : Path) : Prop :=
  ∀ s i t, Step.index s i t ∈ p.steps → sizeOf i < sizeOf e

private theorem indices_push (sm : SmallerIndices base p) (lt : sizeOf base < sizeOf expr)
    (added : ∀ s i t, Step.index s i t = step → sizeOf i < sizeOf expr) :
    SmallerIndices expr {p with steps := p.steps.push step, type := ty} := by
  intro s i t h
  rcases Array.mem_push.mp h with before | last
  · exact Nat.lt_trans (sm s i t before) lt
  · exact added s i t last

private theorem indices_walk (e : Expr) (found : resolveWith.walk field locals e = .ok (some p)) :
    SmallerIndices e p := by
  cases e <;> simp only [resolveWith.walk, pure, Except.pure] at found <;> try {cases found}
  case name n =>
    split at found <;> try {cases found}
    split at found <;> cases found <;> simp [SmallerIndices]
  case field base name =>
    obtain ⟨prev, hit, found⟩ := Core.Result.bind_ok found
    cases prev with
    | none => cases found
    | some q =>
      have sm := indices_walk base hit
      dsimp only at found
      split at found
      · split at found <;> try contradiction
        cases found
        apply indices_push sm (by simp; omega)
        simp
      · obtain ⟨_, _, found⟩ := Core.Result.bind_ok found
        cases found
        apply indices_push sm (by simp; omega)
        simp
      · contradiction
  case index base site i =>
    obtain ⟨prev, hit, found⟩ := Core.Result.bind_ok found
    cases prev with
    | none => cases found
    | some q =>
      have sm := indices_walk base hit
      dsimp only at found
      split at found <;> try contradiction
      cases found
      apply indices_push sm (by simp; omega)
      rintro _ _ _ eq
      cases eq
      simp; omega

theorem resolveWith_smaller (found : resolveWith field locals e = .ok (some p)) : SmallerIndices e p :=
  indices_walk e found

end Vive.Surface.Host
