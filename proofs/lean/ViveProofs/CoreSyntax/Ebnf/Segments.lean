-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Clauses
import ViveProofs.CoreSyntax.Ebnf.MethodRules

/-! The entry ends at ok, or at the closing parenthesis before ok.
    The success clause ends at the first subsequent err. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Signature)
open Grammar.Rule (ref)

structure Segments where
  entry : List String
  yes : List String
  no : List String
  grouped : Bool

namespace Segments

def inputs (s : Segments) := if s.grouped then "(" :: s.entry ++ [")"] else "in" :: s.entry
def words (s : Segments) := s.inputs ++ "ok" :: (s.yes ++ "err" :: s.no)
def bound : Option Bool → List (List String)
  | none => []
  | some true => [["!{spawn}"]]
  | some false => [["!{}"]]

def groups (s : Segments) :=
  (if s.grouped then [["("],s.entry,[")"]] else [["in"],s.entry]) ++
    [["ok"],s.yes,["err"],Header.refusal s.no] ++ bound (Header.authority? s.no) ++ [["\n"]]

def canonical (s : Segments) := (if s.grouped then ")" else "ok") ∉ s.entry ∧ "err" ∉ s.yes

def Entry (s : Segments) (fields : List Vive.Source.Field) :=
  if s.grouped then ∃ fs, Header.GroupedEntry s.entry fs ∧ fields = fs.map Vive.Source.Field.slot
  else Slots s.entry fields

def Forms (s : Segments) (f : Signature) :=
  ∃ entry yes no, s.Entry entry ∧ Header.ExitClause s.yes yes ∧ Header.ExitClause (Header.refusal s.no) no ∧
    f = {entry, ok := yes, err := no, spawn? := Header.authority? s.no}

theorem suffix (no : List String) : Header.refusal no ++ (bound (Header.authority? no)).flatten = no := by
  cases last : no.getLast? with
  | none => simp [Header.refusal,Header.authority?,bound,last]
  | some w =>
    obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp last
    by_cases grant : w = "!{spawn}" <;> by_cases empty : w = "!{}" <;>
      simp [Header.refusal,Header.authority?,bound,grant,empty]

theorem flatten (s : Segments) : s.groups.flatten = s.words ++ ["\n"] := by
  cases g : s.grouped <;> simp [groups,words,inputs,g,←List.append_assoc,suffix] <;> simp

theorem frame (ok : s.canonical) (h : Forms s f) : Header.Frame s.words f := by
  obtain ⟨_,_,_,entry,yes,no,rfl⟩ := h
  cases g : s.grouped <;> simp only [canonical,Entry,words,inputs,g,Bool.false_eq_true,↓reduceIte] at *
  · obtain ⟨_,names,slots⟩ := entry
    exact .frame ok.1 ok.2 names slots yes no
  · obtain ⟨_,slots,rfl⟩ := entry
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact .grouped ok.1 ok.2 slots yes no

theorem frame_iff : Header.Frame ws f ↔ ∃ s : Segments, s.canonical ∧ Forms s f ∧ ws = s.words := by
  constructor
  · intro h
    cases h with
    | frame noOk noErr names slots yes no =>
      exact ⟨⟨_,_,_,false⟩,⟨noOk,noErr⟩,⟨_,_,_,⟨_,names,slots⟩,yes,no,rfl⟩,rfl⟩
    | grouped noClose noErr slots yes no =>
      exact ⟨⟨_,_,_,true⟩,⟨noClose,noErr⟩,⟨_,_,_,⟨_,slots,rfl⟩,yes,no,rfl⟩,by simp [words,inputs]⟩
  · rintro ⟨_,ok,forms,rfl⟩
    exact frame ok forms

end Segments

namespace MethodRules

theorem authority_end (a : Option Bool) : Grouped g (.seq authority (.token "NL")) (Segments.bound a ++ [["\n"]]) := by
  apply Grammar.Derives.seq _ (.token (by decide))
  cases a with
  | none => exact .absent
  | some b =>
    cases b
    · exact .present (.right (.literal (by decide)))
    · exact .present (.left (.literal (by decide)))

theorem form (link : MethodRules g) (s : Segments) :
    Grouped g (ref "storage-signature") s.groups ↔ ∃ f, Segments.Forms s f := by
  have form : (∃ f, s.Forms f) ↔ (∃ a, s.Entry a) ∧
      (∃ y, Header.ExitClause s.yes y) ∧ ∃ n, Header.ExitClause (Header.refusal s.no) n :=
    ⟨fun ⟨_,_,_,_,x,y,z,_⟩ => ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩⟩,
     fun ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩⟩ => ⟨_,_,_,_,x,y,z,rfl⟩⟩
  have typed : (∃ fields fs, Header.GroupedEntry s.entry fs ∧ fields = fs.map Vive.Source.Field.slot) ↔
      ∃ fs, Header.GroupedEntry s.entry fs :=
    ⟨fun ⟨_,_,h,_⟩ => ⟨_,h⟩,fun ⟨_,h⟩ => ⟨_,_,h,rfl⟩⟩
  rw [Grouped.reference link.signature_,form]
  cases kind : s.grouped <;>
    simp [signature,Segments.groups,kind,Grouped.choice,Grouped.reassoc,Grouped.word,Grouped.next,
          authority_end,Grouped.slots,Grouped.typed,Grouped.live,Segments.Entry,typed]

theorem signature_iff (link : MethodRules g) : (∃ f, Signature.parse words = .ok f) ↔
    ∃ s : Segments, s.words = words ∧ s.canonical ∧ Grouped g (ref "storage-signature") s.groups := by
  simp only [link.form,Header.signature_iff,Segments.frame_iff]
  exact ⟨fun ⟨f,s,c,h,e⟩ => ⟨s,e.symm,c,f,h⟩, fun ⟨s,e,c,f,h⟩ => ⟨f,s,c,h,e.symm⟩⟩

end MethodRules
end ViveProofs.CoreSyntax.Ebnf
