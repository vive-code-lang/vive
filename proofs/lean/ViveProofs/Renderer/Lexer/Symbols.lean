-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Span

/-! Punctuation of the scalar C profile, including shift
    assignments, longest pairs and rejected compound prefixes. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

def pair (x y : Char) := String.mk [x,y]
def Assignable (p : String) := p = "<<" ∨ p = ">>"
def Single (x : Char) := x ∈ singles

def Alone (x : Char) (tail : List Char) :=
  ∀ y, tail.head? = some y → pair x y ∉ outside ∧ pair x y ∉ pairTokens

@[simp] theorem alone_nil : Alone x [] := by simp [Alone]
@[simp] theorem alone_cons : Alone x (y::rest) ↔ pair x y ∉ outside ∧ pair x y ∉ pairTokens := by simp [Alone]

private theorem compound (h : pair c d ∈ outside ++ pairTokens) :
    c ∈ pairStarts ∧ c ∈ singles ∧ (spaces d || continuesName d) = false := by
  have mark := (by decide : ∀ p ∈ outside ++ pairTokens, p.toList.head! ∈ singles) _ h
  have tail := (by decide : ∀ p ∈ outside ++ pairTokens,
    p.toList.getLast?.any (fun y => spaces y || continuesName y) = false) _ h
  exact ⟨List.mem_map.mpr ⟨_,h,rfl⟩,mark,tail⟩

private theorem permitted (h : p ∈ pairTokens) : p ∉ outside :=
  (by decide : ∀ p ∈ pairTokens, p ∉ outside) _ h

private theorem assignable_pair (h : Assignable p) : p ∈ pairTokens := by rcases h with rfl|rfl <;> decide

private theorem pair_initial (h : pair x y ∈ pairTokens) : Single x :=
  (compound (List.mem_append.mpr (Or.inr h))).2.1

theorem Single.categories (h : Single x) : spaces x = false ∧ startsName x = false ∧ x.isDigit = false :=
  (by decide : ∀ c ∈ singles, spaces c = false ∧ startsName c = false ∧ c.isDigit = false) _ h

private theorem one_iff : singles.contains x = true ↔ Single x := by simp [Single]

inductive Symbol (c : Char) : List Char → Token → List Char → Prop where
  | one (ok : Single c) (last : Alone c rest) : Symbol c rest (.symbol (String.singleton c)) rest
  | two (ok : pair c y ∈ pairTokens) (last : Assignable (pair c y) → rest.head? ≠ some '=') :
      Symbol c (y::rest) (.symbol (pair c y)) rest
  | assign (ok : Assignable (pair c y)) : Symbol c (y::'='::rest) (.symbol (pair c y ++ "=")) rest

theorem Symbol.head (h : Symbol c cs token rest) : Single c := by
  cases h with
  | one ok => exact ok
  | two ok => exact pair_initial ok
  | assign ok => exact pair_initial (assignable_pair ok)

theorem Symbol.length (h : Symbol c cs token rest) : rest.length ≤ cs.length := by
  cases h <;> simp <;> omega

private theorem single (c : Char) (cs : List Char) (h : Alone c cs) :
    symbol c cs = (if singles.contains c then some (.symbol (String.singleton c),cs) else none) := by
  cases cs with
  | nil => by_cases one : c ∈ singles <;> simp [symbol,punctuator,one]
  | cons d ds =>
    obtain ⟨out,pair_⟩ := h d rfl
    unfold pair at out pair_
    by_cases one : c ∈ singles <;> simp [symbol,punctuator,one,out,pair_]

private theorem paired (ok : pair c d ∈ pairTokens) :
    symbol c (d::cs) = some (if ((pair c d == "<<" || pair c d == ">>") && cs.head? == some '=') then
      (.symbol (pair c d ++ "="),cs.drop 1) else (.symbol (pair c d),cs)) := by
  obtain ⟨start,one,more⟩ := compound (List.mem_append.mpr (Or.inr ok))
  have safe := permitted ok
  unfold pair at ok safe
  cases cs with
  | nil => simp [symbol,punctuator,more,start,one,ok,safe,pair]
  | cons x xs =>
    by_cases h : x = '='
    · subst x
      simp [symbol,punctuator,more,start,one,ok,safe,pair]
      split <;> rfl
    · simp [symbol,punctuator,more,start,one,ok,safe,pair,h]

theorem symbol_iff : symbol c cs = some (token,rest) ↔ Symbol c cs token rest := by
  constructor
  · intro h
    by_cases one : Alone c cs
    · rw [single _ _ one] at h
      split at h
      · rename_i yes
        cases Option.some.inj h
        exact .one (one_iff.mp yes) one
      · contradiction
    cases cs with
    | nil => exact (one alone_nil).elim
    | cons d tail =>
      have safe : pair c d ∉ outside := by
        intro bad
        obtain ⟨start,one,more⟩ := compound (List.mem_append.mpr (Or.inl bad))
        unfold pair at bad
        simp [symbol,punctuator,more,start,one,bad] at h
      have ok : pair c d ∈ pairTokens := Classical.byContradiction fun no => one (alone_cons.mpr ⟨safe,no⟩)
      rw [paired ok] at h
      split at h
      · rename_i cond
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at cond
        obtain ⟨next,rfl⟩ := List.head?_eq_some_iff.mp cond.2
        cases Option.some.inj h
        exact .assign cond.1
      · rename_i cond
        cases Option.some.inj h
        exact .two ok (by simpa [Assignable] using cond)
  · intro h
    cases h with
    | one yes last => rw [single _ _ last,if_pos (one_iff.mpr yes)]
    | two ok last =>
      rw [paired ok]
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
      rw [if_neg (fun h => last h.1 h.2)]
    | assign ok =>
      rw [paired (assignable_pair ok)]
      unfold Assignable at ok
      simp [ok]

end ViveProofs.Renderer.Lexer
