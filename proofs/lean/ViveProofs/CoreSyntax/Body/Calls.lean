-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Extension

/-! A scalar call result can insert copies before and after the call.
    The lowering preserves the preceding code and its source addresses. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body

private abbrev CallState := MProd (Array String) (MProd Proc (Array (String × String)))

theorem appendCall_expands (h : Syntax.appendCall p line name args = .ok q) : Expansion p q := by
  unfold Syntax.appendCall at h
  simp only [pure_bind] at h
  split at h <;> split at h
  all_goals try {cases h; exact Expansion.push ..}
  all_goals
    obtain ⟨raw,_,h⟩ := Result.bind_ok h
    obtain ⟨state,loop,h⟩ := Result.bind_ok h
    have first : Expansion p state.2.1 := by
      apply forIn_keeps (inv := fun s : CallState => Expansion p s.2.1) _ _ loop
      · exact .refl _
      · intro x s prev tr ok
        split at ok
        · split at ok
          · contradiction
          · cases ok
            exact prev.trans (.straight rfl (by simp) rfl)
        · cases ok
          exact prev
    split at h
    · cases h
      exact first.trans (Expansion.push ..)
    · obtain ⟨body,writebacks,h⟩ := Result.bind_ok h
      rw [← Array.forIn_toList] at writebacks
      have code : state.2.1.body.toList <+: body.toList := by
        apply forIn_keeps (inv := fun a : Array Line => state.2.1.body.toList <+: a.toList) _ _ writebacks
        · simp
        · intro x s prev tr ok
          cases ok
          exact prev.trans (by simp)
      split at h <;> cases h
      all_goals refine first.trans (.straight rfl ?_ rfl)
      all_goals first | exact code | exact code.trans (by simp)

theorem appendInstruction_expands (h : appendInstruction resolve p line = .ok q) : Expansion p q := by
  unfold appendInstruction at h
  split at h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    exact appendCall_expands h
  all_goals try obtain ⟨_,_,h⟩ := Result.bind_ok h
  all_goals cases h; exact Expansion.push ..

end ViveProofs.CoreSyntax.Body
