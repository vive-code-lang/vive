-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Host

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open scoped ViveProofs.Scheduling.Scope.Usage

@[usage_steps] theorem projected_still (e expected v) : Still (projected e expected v) keep := by
  unfold projected
  preserve

@[usage_steps] theorem matchArmAnchor_still (names e) : Still (matchArmAnchor names e) keep := by
  unfold matchArmAnchor
  preserve

@[usage_steps] theorem combine_still (s a b) : Still (combine s a b) keep := by
  unfold combine incompatible
  preserve

@[usage_steps] theorem matchResultAnchor_still (t ty arms) : Still (matchResultAnchor t ty arms) keep := by
  unfold matchResultAnchor
  preserve

@[usage_steps] theorem bindOutcomeFields_still (t names v) : Still (bindOutcomeFields t names v) false := by
  unfold bindOutcomeFields
  preserve

theorem place_checks (e : Expr) (plain : ∀ (s : Problem), Checks (ofExpr e) (plainPlace s.env e))
    (idx : ∀ (p : Host.Path), Host.SmallerIndices e p →
      ∀ site pos ty, Host.Step.index site pos ty ∈ p.steps → Checks (ofExpr pos) (Elaboration.expression pos)) :
    Checks (ofExpr e) (place e) := by
  unfold place
  simp only [bind_pure,pure_bind]
  apply Checks.before Still.get
  intro env
  apply Checks.inspect (hostPath_still e) host_reads
  rintro (_ | ⟨p,sm⟩) ok
  · exact plain env
  · change ofExpr e = hostSteps p at ok
    rw [ok]
    dsimp only
    apply Checks.before (lookup_still _)
    intro _
    apply Checks.before (note_still ..)
    intro _
    unfold hostSteps
    with_reducible apply steps
    · intro x hx b
      cases x <;> simp only [hostStep]
      case field | length => preserve
      case index site pos ty =>
        have piece := index_checks (idx p sm site pos ty hx)
        repeat' first | exact piece | usage_step
    · yields

end ViveProofs.Scheduling.Scope.Usage
