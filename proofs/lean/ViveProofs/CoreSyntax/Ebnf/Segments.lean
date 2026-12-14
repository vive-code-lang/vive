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
def bound (a : Option Bool) := (Header.authorityWords a).map ([·])

def groups (s : Segments) :=
  (if s.grouped then [["("],s.entry,[")"]] else [["in"],s.entry]) ++
    [["ok"],s.yes,["err"],Header.refusal s.no] ++ bound (Header.authority? s.no) ++ [["\n"]]

def Entry (s : Segments) (fields : List Vive.Source.Field) :=
  if s.grouped then Header.GroupedEntry s.entry fields
  else Slots s.entry fields

def Forms (s : Segments) (f : Signature) :=
  ∃ entry yes no, s.Entry entry ∧ Header.ExitClause s.yes yes ∧ Header.ExitClause (Header.refusal s.no) no ∧
    f = {entry, ok := yes, err := no, spawn? := Header.authority? s.no}

def canonical (s : Segments) :=
  (if s.grouped then ")" else "ok") ∉ s.entry ∧ "err" ∉ s.yes ∧ ∀ f, s.Forms f → Header.FramePaths f

private theorem Forms.unique (h : Forms s f) (other : Forms s g) : f = g := by
  obtain ⟨a,y,n,entry,yes,no,rfl⟩ := h
  obtain ⟨b,z,m,rest,ok,err,rfl⟩ := other
  have same : a = b := by
    cases kind : s.grouped <;> simp only [Entry,kind,Bool.false_eq_true,↓reduceIte] at entry rest
    · obtain ⟨_,x,first⟩ := entry
      obtain ⟨_,t,second⟩ := rest
      cases Except.ok.inj ((Header.items_iff.mpr x).symm.trans (Header.items_iff.mpr t))
      exact Except.ok.inj ((Header.fields_iff.mpr first).symm.trans (Header.fields_iff.mpr second))
    · exact Except.ok.inj ((Header.grouped_iff.mpr entry).symm.trans (Header.grouped_iff.mpr rest))
  rw [same,Except.ok.inj ((Header.exit_iff.mpr yes).symm.trans (Header.exit_iff.mpr ok)),
    Except.ok.inj ((Header.exit_iff.mpr no).symm.trans (Header.exit_iff.mpr err))]

theorem flatten_bound (a : Option Bool) : (bound a).flatten = Header.authorityWords a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem flatten (s : Segments) : s.groups.flatten = s.words ++ ["\n"] := by
  cases g : s.grouped <;> simp [groups,words,inputs,g,←List.append_assoc,flatten_bound,Header.suffix] <;> simp

theorem frame (ok : s.canonical) (h : Forms s f) : Header.Frame s.words f := by
  have paths := ok.2.2 _ h
  obtain ⟨_,_,_,entry,yes,no,rfl⟩ := h
  cases g : s.grouped <;> simp only [canonical,Entry,words,inputs,g,Bool.false_eq_true,↓reduceIte] at *
  · obtain ⟨_,names,slots⟩ := entry
    exact .frame ok.1 ok.2.1 names slots yes no paths
  · simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact .grouped ok.1 ok.2.1 entry yes no paths

theorem frame_iff : Header.Frame ws f ↔ ∃ s : Segments, s.canonical ∧ Forms s f ∧ ws = s.words := by
  constructor
  · intro h
    have all_ {s : Segments} {f} (read : s.Forms f) (names : Header.FramePaths f) :
        ∀ q, s.Forms q → Header.FramePaths q := fun _ same => read.unique same ▸ names
    cases h with
    | @frame raw y ts fs ok n err noOk noErr names slots yes no paths =>
      have read : Forms ⟨raw,y,n,false⟩ _ := ⟨_,_,_,⟨_,names,slots⟩,yes,no,rfl⟩
      exact ⟨_,⟨noOk,noErr,all_ read paths⟩,read,rfl⟩
    | @grouped raw y fs ok n err noClose noErr slots yes no paths =>
      have read : Forms ⟨raw,y,n,true⟩ _ := ⟨_,_,_,slots,yes,no,rfl⟩
      exact ⟨_,⟨noClose,noErr,all_ read paths⟩,read,by simp [words,inputs]⟩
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
  rw [Grouped.reference link.signature_,form]
  cases kind : s.grouped <;>
    simp [signature,Segments.groups,kind,Grouped.choice,Grouped.reassoc,Grouped.word,Grouped.next,
          authority_end,Grouped.slots,Grouped.typed,Grouped.live,Segments.Entry]

theorem signature_iff (link : MethodRules g) : (∃ f, Signature.parse words = .ok f) ↔
    ∃ s : Segments, s.words = words ∧ s.canonical ∧ Grouped g (ref "storage-signature") s.groups := by
  simp only [link.form,Header.signature_iff,Segments.frame_iff]
  exact ⟨fun ⟨f,s,c,h,e⟩ => ⟨s,e.symm,c,f,h⟩, fun ⟨s,e,c,f,h⟩ => ⟨f,s,c,h,e.symm⟩⟩

end MethodRules
end ViveProofs.CoreSyntax.Ebnf
