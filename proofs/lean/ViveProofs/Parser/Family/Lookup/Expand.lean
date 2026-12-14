-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lookup.Request
import ViveProofs.Parser.Family.Lookup.Document
import ViveProofs.Parser.Family.Lookup.Coverage
import ViveProofs.Parser.Family.Lookup.Standard

/-! The selected search precedes the original code header stripped
    of its lookup suffix. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Vive.Surface.Frame (DeclarationFamily)

theorem present_block : Present (block path lines pos) := fun _ mem =>
  block_filled (List.mem_of_mem_drop mem)

def groupName (d : Source.Declaration) :=
  let family := Source.memberName d.header.words[1]!
  "_codes_" ++ (if family.contains '-' then Identifier.component family else family)

def emitted (doc : Source.Declaration) (r : Request) (ks : List Key) (d : DeclarationFamily) :=
  (rendered d r.operation (groupName doc) ks.toArray ++ [String.intercalate " " (r.plain ++ (Source.codeParts doc.header.words).2)]).map (publish doc.exported)

def Expansion (doc : Source.Declaration) (rows : List String) :=
  ∃ r ks d, Prepared (Source.codeParts doc.header.words).1 r ∧ Plan doc r.field ks ∧ Library ks.toArray d ∧ rows = emitted doc r ks d

private theorem expand_eq (doc : Source.Declaration) (h : doc = block path lines pos)
    (read : request path (pos+1) (Source.codeParts doc.header.words).1 = .ok r) (layout : keys doc r.field = .ok labels) :
    expand path lines pos = (do
      let body ← standard r.operation (groupName doc) labels
      return (body.push (String.intercalate " " (r.plain ++ (Source.codeParts doc.header.words).2))).map (publish doc.exported)) := by
  subst doc
  change request path (pos+1) (Source.codeParts (Vive.Surface.Frame.Codes.namedMacro (Source.catalogTokens lines[pos]!.toSubstring))).1 = .ok r at read
  simp only [expand,read,bind,Except.bind,capture_eq,layout]
  rfl

theorem expand_iff : expand path lines pos = .ok out ↔ Expansion (block path lines pos) out.toList := by
  let doc := block path lines pos
  constructor
  · intro h
    obtain ⟨r,read,rest⟩ := bind_ok h
    obtain ⟨labels,loaded,_⟩ := bind_ok rest
    rw [capture_eq] at loaded
    rw [expand_eq doc rfl read loaded] at h
    obtain ⟨body,selected,rows⟩ := bind_ok h
    obtain ⟨d,hit,sourceRows⟩ := standard_iff.mp selected
    refine ⟨r,labels.toList,d,request_iff.mp read,(keys_iff present_block).mp loaded,(by simpa using hit),?_⟩
    cases rows
    simp [emitted,sourceRows,doc]
  · rintro ⟨r,ks,d,h,m,lib,eq⟩
    have read := (request_iff (path:=path) (number:=pos+1)).mpr h
    have layout := (keys_iff (labels:=ks.toArray) present_block).mpr m
    rw [expand_eq doc rfl read layout]
    rw [standard_iff.mpr ⟨d,lib,show (rendered ..).toArray.toList = _ from rfl⟩]
    simp only [bind,Except.bind,pure,Except.pure,Except.ok.injEq,← Array.toList_inj]
    simpa [emitted,doc] using eq.symm

theorem source_iff (live : pos < (text.splitOn "\n").length) :
    expand path (text.splitOn "\n").toArray pos = .ok out ↔
      Expansion (Codes.Lookup.document path text pos) out.toList := by
  rw [expand_iff,document_eq live]

end Lookup

end ViveProofs.Parser.Family
