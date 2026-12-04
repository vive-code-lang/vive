-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Signatures
import Vive.Core.Result

/-! When the provider catalogue contains no resident roles,
    resolved ownership checking adds no resident parent links. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

open Ownership.Signatures (residentInputs)

variable {e : TypeEnv}

theorem absent (clear : e.residents = {}) (t) : e.hasResident t = false := by
  induction t <;> simp [TypeEnv.hasResident,clear, *]

private def state : ForInStep σ → σ | .done s | .yield s => s

private theorem keep {view : σ → β} {act : α → σ → Except String (ForInStep σ)} {xs : Array α}
    (ok : forIn xs init act = .ok out) (law : ∀ x s p, act x s = .ok p → view (state p) = view s) :
    view out = view init := by
  rw [←Array.forIn_toList] at ok
  generalize xs.toList = ys at ok
  induction ys generalizing init with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨p,step,rest⟩ := bind_ok ok
    have retain := law x _ _ step
    cases p with
    | done s => cases rest; exact retain
    | yield s => exact (ih rest).trans retain

theorem no_inputs (clear : e.residents = {}) (ok : residentInputs e path ps ts = .ok loans) : loans = #[] := by
  unfold residentInputs at ok
  obtain ⟨s,loop,show_⟩ := bind_ok ok
  cases Except.ok.inj show_
  apply keep (view := MProd.snd) loop
  rintro ⟨p,i⟩ ⟨q,v⟩ step h
  dsimp only at h
  simp only [absent clear,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  repeat' first | (cases Except.ok.inj h; rfl) | contradiction | obtain ⟨_,_,h⟩ := bind_ok h | split at h

theorem unresolved (ok : Ownership.Signatures.resolved m = .ok out) (clear : m.types.residents = {}) : out.types = m.types := by
  unfold Ownership.Signatures.resolved at ok
  obtain ⟨inputs,loop,done_⟩ := bind_ok ok
  have held : inputs = m.types.residentInputs := by
    apply keep (view := id) loop
    intro f s p h
    dsimp only at h
    repeat' first
      | (cases Except.ok.inj h; rfl)
      | contradiction
      | (obtain ⟨_,loan,h⟩ := bind_ok h; have empty := no_inputs clear loan; cases empty)
      | obtain ⟨_,_,h⟩ := bind_ok h
      | split at h
  rw [held] at done_
  cases Except.ok.inj done_
  rfl

end ViveProofs.Effects.Environment.Declarations
