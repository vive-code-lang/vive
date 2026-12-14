-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Emission
import ViveProofs.CoreSyntax.Types.Resolve

/-! A scalar call result can insert copies before and after the call.
    The lowering preserves the preceding code and its source addresses. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body

private abbrev CallState := MProd (Array String) (MProd Proc (Array (String × String)))

private theorem stage_emits (place : (line : Line).location = (source : Line).location)
    (emitted : ∀ ws suffix out, emit ws suffix = .ok out → Stamp source out)
    (h : Syntax.stageResults p line name args suffix emit = .ok q) : Emission source p q := by
  unfold Syntax.stageResults at h
  simp only [pure_bind] at h
  obtain ⟨raw,_,h⟩ := Result.bind_ok h
  obtain ⟨state,loop,h⟩ := Result.bind_ok h
  have first : Emission source p state.2.1 := by
    apply forIn_keeps (inv := fun s : CallState => Emission source p s.2.1) _ _ loop
    · exact .same _
    · intro x s prev tr ok
      split at ok
      · split at ok
        · contradiction
        · cases ok
          exact prev.trans (.straight rfl (.one (.generated (by exact place) (different "set" (by decide)))) rfl)
      · cases ok
        exact prev
  split at h
  · obtain ⟨_,write,h⟩ := Result.bind_ok h
    cases h
    exact first.trans (.push _ (emitted _ _ _ write))
  · obtain ⟨_,write,h⟩ := Result.bind_ok h
    obtain ⟨body,writebacks,h⟩ := Result.bind_ok h
    rw [←Array.forIn_toList] at writebacks
    have code : Writes source state.2.1.body body := by
      apply forIn_keeps (inv := fun a : Array Line => Writes source state.2.1.body a) _ _ writebacks
      · exact .one (emitted _ _ _ write)
      · intro x s prev tr ok
        cases ok
        exact prev.push (.generated (by exact place) (different "set" (by decide)))
    split at h <;> cases h
    all_goals refine first.trans (.straight rfl ?_ rfl)
    all_goals first | exact code | exact code.push (.generated (by exact place) (different "jump" (by decide)))

theorem appendCall_emits (h : Syntax.appendCall p line name args = .ok q) : Emission line p q := by
  unfold Syntax.appendCall at h
  simp only [pure_bind] at h
  split at h <;> split at h
  all_goals try {cases h; apply Emission.push; first | exact Stamp.same _ | exact .generated rfl (different "call" (by decide))}
  all_goals
    apply stage_emits _ _ h
    · rfl
    · intro xs suffix out ok
      cases ok
      exact .generated rfl (different "call" (by decide))

private theorem emit_invocation (args : List String) (suffix : List String) (out : Line)
    (run : Syntax.emitInvocation ln name args suffix = .ok out) : Stamp ln out := by
  unfold Syntax.emitInvocation at run
  obtain ⟨_,_,ok⟩ := Result.bind_ok run
  cases ok; exact .generated rfl (different "call" (by decide))

theorem appendSupplied_emits (h : Syntax.appendSupplied p ln c = .ok q) : Emission ln p q := by
  unfold Syntax.appendSupplied at h
  dsimp only at h
  split at h
  · exact stage_emits rfl emit_invocation h
  · obtain ⟨row,write,h⟩ := Result.bind_ok h
    cases h
    exact .push _ (emit_invocation _ _ _ write)

theorem appendCall_expands (h : Syntax.appendCall p line name args = .ok q) : Expansion p q :=
  (appendCall_emits h).toExpansion

/-- The layout operand resolves in the declaring procedure's type scope.
    The physical operand protects a control word and preserves both edges. -/
theorem append_layout_iff (scope : TypeScope) (query : Vive.Source.LayoutQuery)
    (source : line.words = query.op :: dst :: spelling :: edge) :
    appendInstruction scope.resolve p line = .ok q ↔
      ∃ t, Types.Denotes scope p.params (Vive.SourceSlots.operandLabel spelling) t ∧
        q = {p with body := p.body.push {line with
          content := .text (query.op :: dst :: Vive.SourceSlots.operandName spelling :: edge),
          resolvedCall := some [t]}} := by
  have action : appendInstruction scope.resolve p line = (do
      let t ← scope.resolve p.params (Vive.SourceSlots.operandLabel spelling)
      return {p with body := p.body.push (Vive.Frontend.layoutLine line query.op dst spelling edge [t])}) := by
    unfold appendInstruction
    rw [source]
    cases query <;> rfl
  rw [action,Header.bind_iff]
  simp only [Types.resolve_iff,pure,Except.pure,Except.ok.injEq]
  constructor <;> rintro ⟨t,parsed,eq⟩ <;> exact ⟨t,parsed,eq.symm⟩

theorem appendInstruction_emits (h : appendInstruction resolve p line = .ok q) : Emission line p q := by
  unfold appendInstruction at h
  split at h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨_,resolve_,h⟩ := Result.bind_ok h
    have stamp := resolve_stamp resolve_
    split at h
    · exact (appendSupplied_emits h).source stamp
    · exact (appendCall_emits h).source stamp
  case' h_6 => simp only [pure_bind] at h; repeat' split at h
  all_goals first
    | obtain ⟨_,_,h⟩ := Result.bind_ok h
      obtain ⟨_,resolve_,h⟩ := Result.bind_ok h
      have stamp := resolve_stamp resolve_
      cases h
      exact .push _ stamp
    | obtain ⟨_,_,h⟩ := Result.bind_ok h
      cases h
      exact .push _ ⟨rfl,by intro e; cases e⟩
    | cases h
      exact .push _ (.same _)

theorem appendInstruction_expands (h : appendInstruction resolve p line = .ok q) : Expansion p q :=
  (appendInstruction_emits h).toExpansion

end ViveProofs.CoreSyntax.Body
