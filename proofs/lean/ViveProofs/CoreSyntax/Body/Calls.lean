-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Emission

/-! A scalar call result can insert copies before and after the call.
    The lowering preserves the preceding code and its source addresses. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body

private abbrev CallState := MProd (Array String) (MProd Proc (Array (String × String)))

theorem appendCall_emits (h : Syntax.appendCall p line name args = .ok q) : Emission line p q := by
  unfold Syntax.appendCall at h
  simp only [pure_bind] at h
  split at h <;> split at h
  all_goals try {cases h; apply Emission.push; first | exact Stamp.same _ | exact .generated rfl (different "call" (by decide))}
  all_goals
    obtain ⟨raw,_,h⟩ := Result.bind_ok h
    obtain ⟨state,loop,h⟩ := Result.bind_ok h
    have first : Emission line p state.2.1 := by
      apply forIn_keeps (inv := fun s : CallState => Emission line p s.2.1) _ _ loop
      · exact .same _
      · intro x s prev tr ok
        split at ok
        · split at ok
          · contradiction
          · cases ok
            exact prev.trans (.straight rfl (.one (.generated rfl (different "set" (by decide)))) rfl)
        · cases ok
          exact prev
    split at h
    · cases h
      exact first.trans (.push _ (.generated rfl (different "call" (by decide))))
    · obtain ⟨body,writebacks,h⟩ := Result.bind_ok h
      rw [← Array.forIn_toList] at writebacks
      have code : Writes line state.2.1.body body := by
        apply forIn_keeps (inv := fun a : Array Line => Writes line state.2.1.body a) _ _ writebacks
        · exact .one (.generated rfl (different "call" (by decide)))
        · intro x s prev tr ok
          cases ok
          exact prev.push (.generated rfl (different "set" (by decide)))
      split at h <;> cases h
      all_goals refine first.trans (.straight rfl ?_ rfl)
      all_goals first | exact code | exact code.push (.generated rfl (different "jump" (by decide)))

theorem appendCall_expands (h : Syntax.appendCall p line name args = .ok q) : Expansion p q :=
  (appendCall_emits h).toExpansion

theorem appendInstruction_emits (h : appendInstruction resolve p line = .ok q) : Emission line p q := by
  unfold appendInstruction at h
  split at h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨_,resolve_,h⟩ := Result.bind_ok h
    have stamp := resolve_stamp resolve_
    exact (appendCall_emits h).source stamp
  all_goals first
    | obtain ⟨_,resolve_,h⟩ := Result.bind_ok h
      cases h
      exact .push _ (resolve_stamp resolve_)
    | cases h
      exact .push _ (.same _)

theorem appendInstruction_expands (h : appendInstruction resolve p line = .ok q) : Expansion p q :=
  (appendInstruction_emits h).toExpansion

end ViveProofs.CoreSyntax.Body
