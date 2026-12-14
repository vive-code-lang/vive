-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Dimensions
import ViveProofs.CoreSyntax.Import.Stream

/-! An array count needs a suffix or a type argument. A group starting
    past the last `[` or `<` has neither, even across line breaks. -/
namespace ViveProofs.CoreSyntax.Headers.Dimensions
open Vive.Source.Headers (countPrefix)
open Vive.Surface (Site)
open Vive.Surface.Frame.Dimension (uses)
open Vive.Surface.Lexer (ascii byteAt)
open Grammar.Lexer (Ascii Category)
open Text (Suffix width)

private theorem marker_before (s : String) (n : Nat) (bound : n ≤ s.utf8ByteSize)
    (i : Nat) (hi : i < n) (marker : s.getUtf8Byte i (by omega) = ascii '[' ∨
      s.getUtf8Byte i (by omega) = ascii '<') :
    i < countPrefix.scan s n bound := by
  rw [countPrefix.scan,dif_pos (show n > 0 by omega)]
  dsimp only
  split
  · exact hi
  · rename_i miss
    by_cases last : i = n - 1
    · subst i
      simp [Bool.or_eq_true,marker] at miss
    · exact marker_before s (n-1) (by omega) i (by omega) marker
termination_by n

private theorem char_before (h : Suffix s i chars) (mem : a ∈ chars)
    (marker : a = '[' ∨ a = '<') : i < countPrefix s := by
  obtain ⟨pre,rest,rfl⟩ := List.append_of_mem mem
  have head := h.advance
  have small : Ascii a := by obtain rfl|rfl := marker <;> decide
  have live : a.toNat ≠ 0 := by obtain rfl|rfl := marker <;> decide
  have char := (head.head_eq small live).mpr rfl
  rw [byteAt,dif_pos head.inside] at char
  have found : s.getUtf8Byte (i + width pre) head.inside = ascii '[' ∨
      s.getUtf8Byte (i + width pre) head.inside = ascii '<' := by
    rw [char]; obtain rfl|rfl := marker <;> simp
  exact Nat.lt_of_le_of_lt (Nat.le_add_right i _) (marker_before s _ (Nat.le_refl _) _ head.inside found)

private theorem singleton_char (read : Import.Tokens chars site depth pre tail ts)
    (t : Vive.Surface.Token) (mem : t ∈ ts) (one : t.text = String.mk [a]) : a ∈ chars := by
  induction read with
  | end_ | newline =>
    rw [List.mem_singleton] at mem
    subst t
    have size := congrArg String.length one
    simp [Site.token] at size
    exact absurd size (by decide)
  | next _ best _ _ ih =>
    rw [best.split,List.mem_append]
    obtain hit | later := List.mem_append.mp mem
    · left
      simp only [Import.emitted,Category.emitted] at hit
      split at hit
      · simp [Option.map,Option.toList] at hit
        subst t
        have eq := congrArg String.toList one
        simp only [Site.token,String.toList] at eq
        rw [eq]; simp
      · simp at hit
    · exact .inr (ih later)

private theorem unchanged {α : Type} (xs : List Nat) (init : α) (f : Nat → α → Id (ForInStep α))
    (step : ∀ i ∈ xs, f i init = .yield init) : forIn xs init f = pure init := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [step i (by simp),ih (by intro n h; exact step n (by simp [h]))]

theorem no_uses_after (h : Suffix src pos chars) (after_ : countPrefix src ≤ pos)
    (read : Vive.Source.Rows.rowTokens path src pos line col depth #[] = .ok (ts,stop)) :
    uses ts m = #[] := by
  obtain ⟨_,_,words,scan,eq,_⟩ := (Import.rowTokens_iff h).mp read
  simp only [Array.toList_empty,List.nil_append] at eq
  simp only [uses,Std.Range.forIn_eq_forIn_range']
  rw [unchanged]
  · rfl
  intro i hi
  have bound : i < ts.size := by simpa using hi
  have mem : ts[i] ∈ words := eq ▸ Array.mem_toList.mpr (Array.getElem_mem bound)
  have neither (a : Char) (marker : a = '[' ∨ a = '<') : ts[i].text ≠ String.mk [a] := by
    intro one
    have lt := char_before h (singleton_char scan ts[i] mem one) marker
    omega
  have hs : ts[i].text ≠ "[" := neither '[' (.inl rfl)
  have ha : ts[i].text ≠ "<" := neither '<' (.inr rfl)
  simp only [getElem!_pos ts i bound]
  split <;> simp_all

end ViveProofs.CoreSyntax.Headers.Dimensions
