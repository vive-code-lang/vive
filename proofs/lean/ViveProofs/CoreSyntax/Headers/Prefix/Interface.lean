-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Prefix.Phrase

/-! Physical interfaces have at most one private modifier. A
    generic implementation can place the opening angle directly
    after its keyword. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Surface.Frame.Interface (starts keywords)
open Vive.Source.RowHead (after? begins)
open Text (Suffix window)
open File (Authored)

def Bare (xs : List Char) := (∃ tail, xs = "impl<".toList ++ tail) ∨
  ∃ k ∈ ["interface","impl","dynamic"], Phrase xs [k]

def Interface (xs : List Char) :=
  (¬Phrase xs ["private"] ∧ Bare xs) ∨ ∃ before body, Word "private" xs before body ∧ Bare body

private def check (s : Substring) := (s.dropPrefix? "impl<".toSubstring).isSome || keywords.any fun k => begins s [k]

private theorem bare_iff (h : Suffix src i (xs++rest)) : check (window src i xs) ↔ Bare xs := by
  unfold check Bare keywords
  simp only [Bool.or_eq_true,Option.isSome_iff_exists,List.any_eq_true,h.dropPrefix_window,begins_iff h]
  apply or_congr_left
  exact ⟨fun ⟨_,tail,eq,_⟩ => ⟨tail,eq⟩,fun ⟨tail,eq⟩ => ⟨_,tail,eq,rfl⟩⟩

private theorem view (h : Suffix src i (xs++rest)) : starts (window src i xs) ↔ Interface xs := by
  let row := window src i xs
  change check ((after? row "private").getD row) ↔ _
  have seen (a b) (head : Word "private" xs a b) : Phrase xs ["private"] := ⟨a,b,head,True.intro⟩
  have key : begins row ["private"] ↔ Phrase xs ["private"] := begins_iff h
  cases prefix_ : after? row "private" with
  | none =>
    have no : ¬Phrase xs ["private"] := by rw [←key]; simp [begins,prefix_]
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
