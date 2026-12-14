-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Unicode.Sentence
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Join
import ViveProofs.Wire.Decimal
import ViveCodeLookup

/-! The physical Core scanner returns the original name and numeral
    tokens from a row joined by spaces. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Grammar.Lexical (Initial Subsequent)
open CoreSyntax.Header (Name)
open CoreSyntax.Unicode (Whitespace Ends advance Word Sentence)
namespace Render

def Plain (s : String) := s.toList ≠ [] ∧ ∀ c ∈ s.toList, Subsequent c true

theorem plain (h : Name n) : Plain n := by
  obtain ⟨c,cs,eq,first⟩ := h.first
  unfold CoreSyntax.Header.Name Grammar.Lexical.Name at h
  rw [eq] at h
  unfold Plain
  rw [eq]
  exact ⟨by simp,List.forall_mem_cons.mpr ⟨.inl first,h.2⟩⟩

theorem join_name (a : Name x) (b : Name y) : Name (x ++ y) := by
  obtain ⟨c,cs,eq,first⟩ := a.first
  have next := (plain b).2
  unfold CoreSyntax.Header.Name Grammar.Lexical.Name at a ⊢
  rw [eq] at a
  change Grammar.Lexical.Name (String.mk (x.toList ++ y.toList)) true
  unfold Grammar.Lexical.Name
  rw [eq]
  exact ⟨first,List.forall_mem_append.mpr ⟨a.2,next⟩⟩

theorem numeral (n : Nat) : Plain (toString n) := by
  have h := Wire.Numeral.rendered n
  refine ⟨h.nonempty,?_⟩
  intro c mem
  have d := h.digits c mem
  apply (Grammar.Lexical.subsequent_iff ..).mp
  simp [Char.isAlphanum,d]

private theorem data (h : Subsequent c true) : ¬ Ends {} c ∧ advance {} c = {} := by
  have neq {x : Char} (bad : ¬ Subsequent x true) : c ≠ x := fun eq => bad (eq ▸ h)
  constructor
  · rintro ⟨_,rfl | ⟨_,(rfl|rfl|rfl|rfl)|rfl|rfl⟩⟩
    all_goals exact (by unfold Subsequent Initial; decide : ¬ Subsequent _ true) h
  · have quote := neq (x:='"') (by unfold Subsequent Initial; decide)
    have left := neq (x:='<') (by unfold Subsequent Initial; decide)
    have right := neq (x:='>') (by unfold Subsequent Initial; decide)
    have colon := neq (x:=':') (by unfold Subsequent Initial; decide)
    have bracket := neq (x:='[') (by unfold Subsequent Initial; decide)
    simp [advance,quote,left,right,colon,bracket]

private theorem atom (h : ∀ c ∈ cs, Subsequent c true) (end_ : Word {} tail [] tail) :
    Word {} (cs ++ tail) cs tail := by
  induction cs with
  | nil => exact end_
  | cons c cs ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨no,neutral⟩ := data yes
    exact .char no (neutral.symm ▸ ih rest)

theorem joined (ws : List String) (h : ∀ s ∈ ws, Plain s) : Sentence (String.intercalate " " ws).toList ws := by
  induction ws with
  | nil => exact .eof
  | cons x xs ih =>
    obtain ⟨⟨nonempty,ok⟩,rest⟩ := List.forall_mem_cons.mp h
    cases x with
    | mk cs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        by_cases last : xs = []
        · subst xs
          have read := atom ok .eof
          rw [List.append_nil] at read
          exact .word read .eof
        · rw [Text.intercalate_cons _ _ _ last]
          let tail := (String.intercalate " " xs).toList
          have read := atom ok (tail:=' '::tail) (.stop (by decide))
          change Sentence ((c::cs) ++ [' '] ++ tail) _
          rw [List.append_assoc]
          exact .word read (.gap (.inl rfl) (ih rest))

theorem tokens (ws : List String) (h : ∀ s ∈ ws, Plain s) : Vive.Source.tokens (String.intercalate " " ws) = ws :=
  (CoreSyntax.Unicode.tokens_iff _).mpr (joined ws h)

def text (ns : List Nat) := "  " ++ String.intercalate " " (ns.map toString)

theorem tokens_text (ns : List Nat) : Vive.Source.tokens (text ns) = ns.map toString := by
  apply (CoreSyntax.Unicode.tokens_iff _).mpr
  refine .gap (.inl rfl) (.gap (.inl rfl) (joined _ ?_))
  intro x mem
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  exact numeral n

end Render

end ViveProofs.Codes.Lookup.Producer
