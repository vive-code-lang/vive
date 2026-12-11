-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Ranges
import ViveProofs.Inference.Package.Load

/-! A parsed public scheme starts at its visibility keyword and
    ends at the closing brace or semicolon of its body. The required definition
    copies that entire source window, preserving all Unicode text
    and trivia. Its coordinates are valid by construction. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (schemeText sourceScheme SourceScheme isolatedScheme)
open Parser.Declarations (Closing Document)
open Text.Document (At here position_of_parts at_iff fragment fragment_of_parts)

/-- The captured suffix includes the body’s closing token. -/
def statement (gap : List Char) := "pub".toList ++ gap

structure Region (text : String) (d : Decl) (before gap after : List Char) : Prop where
  first : d.span.1.text = "pub"
  last : Closing d.value d.span.2
  parts : text.toList = before ++ statement gap ++ after
  start : d.span.1.toSite = here before
  stop : ∃ middle, gap = middle ++ d.span.2.text.toList ∧
    d.span.2.toSite = here (before ++ "pub".toList ++ middle)

theorem Region.of_window {d : Decl} {text : String} (window : d.span.1.text = "pub" ∧ Closing d.value d.span.2 ∧
    Grammar.Lexer.Window (.atPosition 1 1) text.toList d.span.1 d.span.2) : ∃ pre gap post, Region text d pre gap post := by
  obtain ⟨l,r,pre,gap,post,parts,start,stop⟩ := window
  rw [l] at parts stop
  exact ⟨pre,gap ++ d.span.2.text.toList,post,l,r,
    by simpa only [statement,List.append_assoc] using parts,start,gap,rfl,stop⟩

theorem Contract.region (c : Contract d fn b) (parsed : Document path text role src) (mem : d ∈ src.declarations) :
    ∃ pre gap post, Region text d pre gap post := Region.of_window (parsed.window mem c.2.1 ⟨fn,c.1,c.2.2.1.2.2⟩)

def definition (src : ParsedModule) (gap : List Char) := wrap src.name.text (String.mk (statement gap))

theorem Region.authored (h : Region text d pre gap post) (src : ParsedModule) :
    Authored text src d (definition src gap) := by
  obtain ⟨middle,suffix,stop⟩ := h.stop
  let tail := pre ++ "pub".toList ++ middle
  have first : text.toList = pre ++ (statement gap ++ post) := by rw [h.parts,List.append_assoc]
  have last : text.toList = tail ++ (d.span.2.text.toList ++ post) := by
    simp only [h.parts,tail,statement,suffix,List.append_assoc]
  have left : At text d.span.1.toSite pre.length := by
    rw [h.start,←at_iff]
    exact position_of_parts first (by change _ :: _ ≠ [];simp)
  have right : At text d.span.2.toSite tail.length := by
    rw [stop,←at_iff]
    apply position_of_parts last
    obtain ⟨_,_,_,_,markers⟩ := h.last
    rcases markers with ⟨_,close⟩|⟨_,close⟩ <;> rw [close] <;> change _ :: _ ≠ [] <;> simp
  have limit : tail.length + d.span.2.text.length ≤ text.length := by
    change tail.length + d.span.2.text.toList.length ≤ text.toList.length
    simp only [last,List.length_append]
    omega
  have size : tail.length + d.span.2.text.length = pre.length + (statement gap).length := by
    change tail.length + d.span.2.text.toList.length = _
    simp only [tail,statement,suffix,List.length_append,Nat.add_assoc]
  refine ⟨pre.length,tail.length,left,right,by simp [tail,List.length_append],limit,?_⟩
  rw [size,fragment_of_parts h.parts]
  rfl

theorem Region.copy (h : Region text d pre gap post) (src : ParsedModule) (path : String) :
    schemeText path (Authoring.Document.ofString text) src d = .ok (definition src gap) :=
  (authored_iff ..).mpr (h.authored src)

private theorem Contract.same (first : Contract d fn b) (next : Contract d g k) : fn = g ∧ b = k :=
  Prod.mk.inj (Option.some.inj (first.candidate.symm.trans next.candidate))

/-- After recognizing the authored declaration, the rigid check is
    the only remaining condition for constructing its package payload. -/
theorem parsed_payload (parsed : Document path text role src) (mem : d ∈ src.declarations) (c : Contract d fn b) :
    ∃ pre gap post, Region text d pre gap post ∧ ∀ p,
      sourceScheme path (Authoring.Document.ofString text) src d = .ok p ↔
        p.unit = isolatedScheme src d ∧ p.source = definition src gap ∧ Accepted path p.unit d fn b p.requirements := by
  obtain ⟨pre,gap,post,region⟩ := c.region parsed mem
  refine ⟨pre,gap,post,region,fun p => ?_⟩
  rw [payload_iff]
  unfold Payload
  rw [← text_iff path,region.copy,Except.ok.injEq]
  constructor
  · rintro ⟨unit,eq,g,k,head,ok⟩
    obtain ⟨rfl,rfl⟩ := c.same head
    exact ⟨unit,eq.symm,ok⟩
  · rintro ⟨unit,eq,ok⟩
    exact ⟨unit,eq.symm,fn,b,c,ok⟩

theorem Required.window (req : Required m row d payload) (field : row.getObjValAs? String "source" = .ok text) :
    ∃ pre gap post, Region text d pre gap post ∧ payload.source = definition payload.unit gap := by
  obtain ⟨_,source,parse,ready⟩ := req.source
  cases Except.ok.inj (source.symm.trans field)
  obtain ⟨fn,b,c⟩ := req.header.2.2
  obtain ⟨pre,gap,post,region,issued⟩ := parsed_payload parse (by simp [req.header.2.1]) c
  exact ⟨pre,gap,post,region,((issued payload).mp ((payload_iff ..).mpr ready)).2.1⟩

end ViveProofs.Inference.Package
