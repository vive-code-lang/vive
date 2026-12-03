-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Clauses
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! The physical reader ends its entry at the first standalone ok,
    and its success clause at the first subsequent err. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Signature)
open Grammar.Rule (ref)

structure Segments where
  entry : List String
  yes : List String
  no : List String

namespace Segments

def words (s : Segments) := "in" :: (s.entry ++ "ok" :: (s.yes ++ "err" :: s.no))
def groups (s : Segments) := [["in"], s.entry, ["ok"], s.yes, ["err"], s.no, ["\n"]]

def canonical (s : Segments) := "ok" ∉ s.entry ∧ "err" ∉ s.yes

def Forms (s : Segments) (f : Signature) :=
  ∃ entry yes no, Slots s.entry entry ∧ Header.ExitClause s.yes yes ∧ Header.ExitClause s.no no ∧
    f = {entry, ok := yes, err := no}

theorem flatten (s : Segments) : s.groups.flatten = s.words ++ ["\n"] := by simp [groups,words]

theorem frame (ok : s.canonical) (h : Forms s f) : Header.Frame s.words f := by
  obtain ⟨_,_,_,⟨_,names,slots⟩,yes,no,rfl⟩ := h
  exact .frame ok.1 ok.2 names slots yes no

theorem frame_iff : Header.Frame ws f ↔ ∃ s : Segments, s.canonical ∧ Forms s f ∧ ws = s.words := by
  constructor
  · intro h
    cases h with
    | frame noOk noErr names slots yes no =>
      exact ⟨⟨_,_,_⟩,⟨noOk,noErr⟩,⟨_,_,_,⟨_,names,slots⟩,yes,no,rfl⟩,rfl⟩
  · rintro ⟨_,ok,forms,rfl⟩
    exact frame ok forms

end Segments

namespace MethodRules

theorem form (link : MethodRules g) (s : Segments) :
    Grouped g (ref "storage-signature") s.groups ↔ ∃ f, Segments.Forms s f := by
  rw [Grouped.reference link.signature_]
  simp only [signature,Segments.groups,Grouped.word,Grouped.next,Grouped.newline,
    Grouped.slots,Grouped.live,true_and,and_true]
  exact ⟨fun ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩⟩ => ⟨_,_,_,_,x,y,z,rfl⟩,
    fun ⟨_,_,_,_,x,y,z,_⟩ => ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩⟩⟩

theorem signature_iff (link : MethodRules g) : (∃ f, Signature.parse words = .ok f) ↔
    ∃ s : Segments, s.words = words ∧ s.canonical ∧ Grouped g (ref "storage-signature") s.groups := by
  simp only [link.form,Header.signature_iff,Segments.frame_iff]
  exact ⟨fun ⟨f,s,c,h,e⟩ => ⟨s,e.symm,c,f,h⟩, fun ⟨s,e,c,f,h⟩ => ⟨f,s,c,h,e.symm⟩⟩

end MethodRules
end ViveProofs.CoreSyntax.Ebnf
