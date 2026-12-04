-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Permit

/-! The restricted-call opcode contains a bracketed policy.
    The expansion used for grammar search preserves the packed
    spelling and is complete for the maintained permit rule. -/
namespace ViveProofs.CoreSyntax.Ebnf.Restricted
open Grammar (Rule Rules)
open Grammar.Rule (ref literal)
open Call.Permissions (enclosed encloses limit_iff Limits)
open Vive.Core.Effects (callSpelling parseLimit)
open PermitRule (Names Word)
open Text (Delimited)

abbrev permits := separated ',' (ref "permit") (ref "permit")
abbrev items := Rule.optional permits
def form := Rule.seq (literal "call.permit[") (.seq items (literal "]"))

def Syntax (s : String) :=
  ∃ body, enclosed s body ∧ (body = "" ∨ ∃ ws, Delimited ',' body.toList ws ∧ ∀ w ∈ ws, Word w)

private theorem wrapped : Packed g form w ↔ ∃ body, enclosed w body ∧ Packed g items body := by
  simp only [form,Packed.seq_iff,Packed.lit_iff]
  constructor
  · rintro ⟨_,_,rfl,rfl,body,_,rfl,shape,rfl⟩
    exact ⟨body,by simp [enclosed,String.toList],shape⟩
  · rintro ⟨body,bounds,shape⟩
    exact ⟨"call.permit[",body ++ "]",String.ext (by simpa [enclosed,String.toList] using bounds),rfl,body,"]",rfl,shape,rfl⟩

theorem syntax_iff (r : PermitRule g) : Packed g form w ↔ Syntax w := by
  simp only [wrapped,items,Packed.optional_iff,permits,Packed.delimited_iff (PermitRule.comma r),PermitRule.syntax_iff r,Syntax]

theorem resolved (r : PermitRule g) (names : Names args) (h : Limits args word ps) : Packed g form word := by
  apply (syntax_iff r).mpr
  obtain ⟨body,bounds,c⟩ := h
  refine ⟨body,bounds,?_⟩
  cases c with
  | empty => exact .inl rfl
  | items _ d all =>
    refine .inr ⟨_,d,?_⟩
    intro w m
    obtain ⟨_,_,p⟩ := all.left m
    exact PermitRule.member names p

def expand (body : String) := if body = "" then [] else pieces ',' PermitRule.terminals body

def terminals (word : String) :=
  if word.startsWith "call.permit[" && word.endsWith "]" then
    ["call.permit["] ++ expand ((word.drop 12).dropRight 1) ++ ["]"]
  else [word]

private theorem body_packs : Preserves expand := by
  intro w
  unfold expand
  split
  · rename_i eq; rw [eq]; rfl
  · exact Pieces.preserves PermitRule.preserves w

theorem preserves : Preserves terminals := by
  intro w
  unfold terminals
  split
  · rename_i ok
    obtain ⟨body,bounds⟩ := (encloses w).mp ok
    rw [bounds.inside,pack_append,pack_append,pack_one,pack_one,body_packs]
    exact String.ext bounds.symm
  · exact pack_one _

private theorem body_emits (r : PermitRule g) : Emits expand g items := by
  intro w h
  unfold expand
  split
  · exact .absent
  · rename_i ne
    rcases Packed.optional_iff.mp h with empty | some_
    · exact (ne empty).elim
    · exact .present (Pieces.separated (PermitRule.comma r) (PermitRule.comma r) (PermitRule.emits r) (PermitRule.emits r) w some_)

theorem emits (r : PermitRule g) : Emits terminals g form := by
  intro w h
  obtain ⟨body,bounds,shape⟩ := wrapped.mp h
  rw [terminals,if_pos ((encloses _).mpr ⟨body,bounds⟩),bounds.inside,List.append_assoc]
  exact .seq (literal_iff.mpr rfl) (.seq (body_emits r _ shape) (literal_iff.mpr rfl))

theorem terminals_iff (r : PermitRule g) : Accepts g form (terminals w) ↔ Syntax w :=
  (Pieces.exact_iff preserves (emits r)).trans (syntax_iff r)

theorem named (r : PermitRule g) (args : Names names) (h : parseLimit op names = .ok ps) :
    Accepts g form (terminals op) :=
  emits r op (resolved r args (limit_iff.mp h))

theorem canonical (r : PermitRule g) (h : parseLimit op names = .ok ps) :
    Accepts g form (terminals (callSpelling ps)) :=
  named r (by simp [Names]) (Call.Permissions.reparse h [])

end ViveProofs.CoreSyntax.Ebnf.Restricted
