-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Prefix.Phrase

/-! Physical interfaces have an optional pub modifier. A
    generic implementation can place the opening angle directly
    after its keyword. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Surface.Frame.Interface (starts keywords)
open Vive.Source.RowHead (after? begins anyWord)
open Text (Suffix window)
open File (Authored)

def Bare (xs : List Char) := (∃ tail, xs = "impl<".toList ++ tail) ∨
  ∃ k ∈ ["interface","impl","dynamic"], Phrase xs [k]

def Interface (xs : List Char) :=
  (¬Phrase xs ["pub"] ∧ Bare xs) ∨ ∃ before body, Word "pub" xs before body ∧ Bare body

theorem anyWord_eq (row : Substring) (keys : List String) :
    anyWord row keys = keys.any fun k => begins row [k] := by
  induction keys with
  | nil => rfl
  | cons k ks ih => rw [anyWord,ih]; rfl

private def check (s : Substring) := (Vive.Source.RowHead.dropPrefix? s "impl<").isSome || anyWord s keywords

private theorem bare_iff (h : Suffix src i (xs++rest)) : check (window src i xs) ↔ Bare xs := by
  simp only [check,anyWord_eq,Bare,keywords,Bool.or_eq_true,match_iff h,List.any_eq_true,begins_iff h]

private theorem view (h : Suffix src i (xs++rest)) : starts (window src i xs) ↔ Interface xs := by
  let row := window src i xs
  change check ((after? row "pub").getD row) ↔ _
  have seen (a b) (head : Word "pub" xs a b) : Phrase xs ["pub"] := ⟨a,b,head,True.intro⟩
  have key : begins row ["pub"] ↔ Phrase xs ["pub"] := begins_iff h
  cases prefix_ : after? row "pub" with
  | none =>
    have no : ¬Phrase xs ["pub"] := by rw [←key]; simp [begins,prefix_]
    constructor
    · exact fun ok => .inl ⟨no,(bare_iff h).mp ok⟩
    · rintro (⟨_,body⟩|⟨_,_,bad,_⟩)
      · exact (bare_iff h).mpr body
      · exact (no (seen _ _ bad)).elim
  | some sub =>
    obtain ⟨front,tail,head,rfl⟩ := (after_iff h).mp prefix_
    constructor
    · exact fun ok => .inr ⟨front,tail,head,(bare_iff (head.after h)).mp ok⟩
    · rintro (⟨no,_⟩|⟨f,t,first,body⟩)
      · exact (no (seen _ _ head)).elim
      · have other := (after_iff h).mpr ⟨f,t,first,rfl⟩
        have eq := Option.some.inj (prefix_.symm.trans other)
        rw [eq]; exact (bare_iff (first.after h)).mpr body

theorem interface_iff (h : Authored text row) : starts row.slice ↔ Interface row.slice.toString.toList := by
  obtain ⟨_,source⟩ := h.spelling
  have eq := view source
  rwa [h.window] at eq

end ViveProofs.CoreSyntax.Headers.Prefix
