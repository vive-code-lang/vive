-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Site
import Vive.Surface.Frame.Family.Pass

/-! The named template and its two optional mode delimiters have
    different authors. Its rows come from the provider's physical
    source and each delimiter comes from the invocation site. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open CoreSyntax.Comments (Input)
open Output (NamedRow Located)
open Collection (Origin site)
open Diagnostics.Substitution (Segment sourceOffset)
open Vive.Surface.Frame.FamilyPass (original)

theorem provider (input : Origin d.file src key d) (member : (d.file,src) ∈ texts) (at_ : j < d.body.size)
    (made : Located src d.body[j] (site d j keys) out) : Original texts path out := by
  have pos := input.parameters.2.1
  have hi : 0 < (site d j keys).number := by simp [site]; omega
  exact located made hi rfl member

theorem namedRow {u : Vive.Surface.Frame.DeclarationFamily.Use} (defs : Scope texts fs) (found : Declared.Present fs u.name u.family) (row : NamedRow u pad which i r)
    (live : i < u.family.body.size) : Original texts path r := by
  obtain ⟨src,at_,_,origin⟩ := defs _ _ found
  exact provider origin at_ live (row.located origin live)

theorem marks (src : (path,text) ∈ texts) (at_ : Site text n) (entry final) : All texts path (Output.marks n entry final) := by
  unfold Output.marks
  split
  · simp [All]
  · intro x mem
    rw [List.mem_singleton.mp mem]
    obtain ⟨raw,hit⟩ := at_
    exact ⟨text,raw,src,hit,.inr (.inl .policy)⟩

theorem enter (src : (path,text) ∈ texts) (at_ : Site text n) :
    All texts path [Vive.Surface.Frame.FamilyOutput.enter n] := by
  intro r hit
  rw [List.mem_singleton.mp hit]
  obtain ⟨raw,field⟩ := at_
  exact ⟨text,raw,src,field,.inr (.inl .enter)⟩

theorem dedent (src : (path,text) ∈ texts) (at_ : Site text n) :
    All texts path [Vive.Surface.Frame.FamilyOutput.dedent n] := by
  intro r hit
  rw [List.mem_singleton.mp hit]
  obtain ⟨raw,field⟩ := at_
  exact ⟨text,raw,src,field,.inr (.inl .dedent)⟩

theorem named (h : Output.Named u n prior rows) (defs : Scope texts fs) (found : Declared.Present fs u.name u.family)
    (src : (path,text) ∈ texts) (site : Site text n) : All texts path rows := by
  obtain ⟨body_,_,copy,_,rfl⟩ := h
  have center : All texts path body_ := by
    intro r mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨live,read⟩ := copy.member hit
    exact namedRow defs found (by simpa using read) live
  exact ((marks src site _ _).append center).append (marks src site _ _)

theorem selection (h : Output.Selection path b out) (region : Block path lines first b)
    (read : Input text lines) (src : (path,text) ∈ texts) : All texts path out := by
  intro r mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,_,map⟩ := h.source region read hit
  exact located map (Nat.zero_lt_succ _) rfl src

private theorem copied {raw line : String} (same : raw.length = line.length) : Mapped raw (original n line) := by
  refine ⟨line,[⟨line.toList,none⟩],same,rfl,by simp,by simp [original,Segment.output],?_⟩
  intro i
  simp [sourceOffset,Segment.output,original,RowOrigin.column]
  split <;> omega

theorem direct (src : (path,text) ∈ texts) (read : Input text lines) (live : i < lines.size) :
    Original texts path (original (i+1) lines[i]!) := by
  rw [getElem!_pos lines i live]
  obtain ⟨raw,where_,width⟩ := authored read live
  exact ⟨text,raw,src,where_,.inl (copied width)⟩

theorem lookup (exp : Lookup.Expansion (Lookup.block path lines i) rows) (src : (path,text) ∈ texts)
    (read : Input text lines) (live : i < lines.size) : All texts path (rows.map (original (i+1))) := by
  obtain ⟨raw,where_,_⟩ := authored read live
  intro x mem
  obtain ⟨line,at_,rfl⟩ := List.mem_map.mp mem
  exact ⟨text,raw,src,where_,.inr (.inr (.inl ⟨lines,rows,read,exp,at_,rfl,rfl⟩))⟩

end Authorship

end ViveProofs.Parser.Family
