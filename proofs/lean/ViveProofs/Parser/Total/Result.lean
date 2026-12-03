-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ResultOrder
import ViveProofs.Parser.Total.Pass

/-! A source parser has either a value or a located diagnostic.
    This property composes through scanning and parsing, and
    excludes the undefined result in a recursive expansion. -/
namespace ViveProofs.Parser.Total
open Vive.Surface

theorem Diagnostic.nonempty (h : Diagnostic path msg) : msg ≠ "" := by
  obtain ⟨site,code,detail,_,eq⟩ := h
  intro empty
  rw [empty,failAt] at eq
  have len := congrArg String.length (Except.error.inj eq)
  have colon : (toString ":").length = 1 := rfl
  simp [colon] at len

theorem Preserves.failure (ok : Preserves p s) (read : Pass.finish p s = .error msg) : Diagnostic s.path msg := by
  unfold Pass.finish at read
  cases h : p s with
  | ok _ _ => rw [h] at read; contradiction
  | error e t =>
    rw [h] at read
    cases read
    exact (ok.diagnostic h).2

def Result (path : String) : Except String α → Prop
  | .ok _ => True
  | .error msg => Diagnostic path msg

theorem Result.failure (ok : Result path a) (e : a = .error msg) : Diagnostic path msg := by
  rw [e] at ok
  exact ok

theorem Result.bind {p : Except String α} {k : α → Except String β}
    (ok : Result path p) (after : ∀ a, p = .ok a → Result path (k a)) : Result path (p >>= k) := by
  cases p with
  | error msg => exact ok
  | ok value => exact after value rfl

theorem Result.syntaxError (site : Site) (detail : String) :
    Result path (failAt path site "S_SYNTAX" detail : Except String α) :=
  ⟨site,"S_SYNTAX",detail,by simp [Total.Code],rfl⟩

theorem Result.finish (read : Preserves p s) : Result s.path (Pass.finish p s) := by
  cases got : Pass.finish p s with
  | ok _ => trivial
  | error _ => exact read.failure got

theorem Result.scan (h : Grammar.Lexer.Scan mode path pos cs out) : Result path out := by
  induction h with
  | eof => trivial
  | @consume c cs x _ site rem best live tail ih => cases rem <;> first | trivial | exact ih
  | reject => exact Result.syntaxError _ _

theorem Result.lexFrame (path src n) : Result path (Vive.Surface.lexFrame path src n) := by
  cases read : Vive.Surface.lexFrame path src n with
  | ok _ => trivial
  | error msg => exact Result.scan (Grammar.Lexer.lexMixed_error_iff.mp read)

open scoped Vive.Analysis.ResultOrder
open Lean.Order

theorem Result.defined {α : Type} {r : Except String α} (ok : Result path r) : r ≠ (⊥ : Except String α) := by
  have low := bot_le (Except.error "" : Except String α)
  change FlatOrder.rel (b:=Except.error "") (⊥ : Except String α) _ at low
  intro bad
  rw [←bad] at low
  cases low <;> exact (ok.failure rfl).nonempty rfl

end ViveProofs.Parser.Total
