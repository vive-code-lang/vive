-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Directive
import ViveProofs.Diagnostics.Substitution.Columns

/-! The first lexical segment of an emitted directive began as a
    brace interpolation, a bound symbol, or a retained name prefix.
    No restriction on the spelling of the substituted value is needed. -/
namespace ViveProofs.Parser.Family
open Diagnostics.Substitution (parts Segment identifier)
open Vive.Surface.Frame.Substitution (text)
open Std (HashMap)

namespace Mode

export Diagnostics.Substitution (rendered text_eq)

private def initial (c : Char) := c.isAlpha || c == '_'

private theorem usable (h : initial c) : identifier c := by
  simp only [initial,Bool.or_eq_true] at h
  rcases h with h | h <;> simp [identifier,Char.isAlphanum,h]

private theorem head_symbol (env : HashMap String String) (h : initial c) :
    let xs := (c::cs).takeWhile identifier
    Diagnostics.Substitution.token env c cs = ⟨xs,env[String.mk xs]?⟩ := by
  have ok := usable h
  have marks : c ≠ '#' ∧ c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '`' := by
    repeat' first | constructor | intro a; subst c; contradiction
  simp [Diagnostics.Substitution.token,ok,marks,show (c.isAlpha || c == '_') from h]

private theorem original (never : c ≠ '{') (no : ¬initial c) :
    (rendered env (c::cs)).head? = some c := by
  have unbound : (Diagnostics.Substitution.token env c cs).value? = none := by
    unfold initial at no
    simp only [Diagnostics.Substitution.token,if_neg no,beq_eq_false_iff_ne.mpr never,Bool.false_eq_true,↓reduceIte]
    split <;> first | rfl | split <;> rfl
  obtain ⟨live,tail,split_⟩ := Diagnostics.Substitution.consumes env c cs
  rw [rendered,parts,List.flatMap_cons,Segment.output,unbound]
  cases hx : (Diagnostics.Substitution.token env c cs).original with
  | nil => contradiction
  | cons d xs =>
    rw [hx] at split_
    have same := (List.cons.inj split_).1
    simp [hx,same]

theorem leading (hit : (rendered env xs).head? = some 'a') :
    let name := xs.takeWhile identifier
    xs.head? = some '{' ∨ (name ≠ [] ∧ ((env[String.mk name]?).isSome ∨ name <+: rendered env xs)) := by
  cases xs with
  | nil => simp [rendered,parts] at hit
  | cons c cs =>
    by_cases brace : c = '{'
    · exact .inl (congrArg some brace)
    have id : initial c := by
      by_cases yes : initial c
      · exact yes
      · rw [original brace yes] at hit
        cases hit; decide
    refine .inr ⟨by simp [usable id],?_⟩
    cases bound : env[String.mk ((c::cs).takeWhile identifier)]? with
    | some _ => exact .inl rfl
    | none =>
      right
      rw [rendered,parts,List.flatMap_cons,head_symbol env id,Segment.output,bound]
      exact ⟨_,rfl⟩

end Mode

end ViveProofs.Parser.Family
