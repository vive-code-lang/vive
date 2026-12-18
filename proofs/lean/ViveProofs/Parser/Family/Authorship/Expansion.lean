-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Composed
import ViveProofs.Parser.Family.Authorship.Column
import ViveProofs.Parser.Family.Authorship.Projection
import ViveProofs.Parser.Family.Lines.Expansion
import ViveProofs.Parser.Family.Fragment.Source

/-! Each addressed expansion has an authored root in the first
    pass. Every subsequent fragment hop inherits a valid caller
    and a valid child. The final row's location is therefore in
    its named input file, including when no fragment was involved. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open CoreSyntax.Comments (Input)
open Expansion (Address Reached)
open Fragment (Hop Chain)
open Vive.Source (expandFrame)
open Vive.Source.Rows (all)

private theorem iterated (h : Pass.Iteration path lines mask s b p) : ∃ i, Body lines i b.body := by
  unfold Pass.Iteration at h
  split at h
  · obtain ⟨_,_,_,part,eq⟩ := h; cases eq
    exact ⟨_,part⟩
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h
  · obtain ⟨_,_,_,_,_,part,eq⟩ := h; cases eq
    exact ⟨_,part⟩
  obtain ⟨_,_,_,part⟩ := h.1
  exact ⟨_,part⟩

theorem step (h : Pass.Step path lines mask fs s e t) (live : s.pos < lines.size)
    (defs : Scope texts fs) (src : (path,text) ∈ texts) (read : Input text lines) : All texts path e.rows := by
  obtain ⟨raw,where_,_⟩ := authored read live
  cases h with
  | hidden | literal =>
    intro r hit
    rw [List.mem_singleton.mp hit]
    exact direct src read live
  | project _ made => exact projected (Projection.expanded made) live src read
  | assembly _ _ _ emits =>
    apply assemblyLeaf src emits
    intro j found
    simpa [Nat.add_right_comm] using authored read found
  | definition => simp [All]
  | lookup _ exp => exact lookup exp src read live
  | repeated _ call _ _ emit _ => exact repeated emit defs call.resolves.1 src ⟨raw,where_⟩
  | instance_ _ call _ emit _ => exact named emit defs call.resolves.1 src ⟨raw,where_⟩
  | selection _ region emit _ => exact selection emit region.flat read src
  | instances _ region built =>
    obtain ⟨_,part⟩ := iterated region
    dsimp only
    have content := composed built part read defs src
    rw [Pass.enclose_rows]
    split
    · have head : All texts path [Pass.copy lines s.pos] := by
        intro r hit
        rw [List.mem_singleton.mp hit]
        exact direct src read live
      exact (head.append content).append (dedent src ⟨raw,where_⟩)
    · exact content

def Linked (texts : Texts) (path : String) (hop : Hop) := Displayed texts path hop.caller ∧ Displayed texts path hop.child

private theorem successors (h : Chain path fs active first hops r) (defs : Scope texts fs.families)
    (initial : Displayed texts path first) : (∀ hop ∈ hops, Linked texts path hop) ∧ Displayed texts path r := by
  induction h with
  | nil => simp [initial]
  | @next a x hs r edge _ ih =>
    have child : Displayed texts path x.child := by
      rcases edge.row with got | ⟨_,live,raw,edits,row,change⟩
      · obtain ⟨v,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? got)
        obtain ⟨base,es,src,trail⟩ := initial
        rw [←eq]
        exact ⟨base,_,src,.argument trail x.use v⟩
      · obtain ⟨src,at_,_,origin⟩ := defs _ _ edge.use.resolved.1
        have located := Fragment.locatedIn (row.located origin live) (a.enter x.caller x.use)
        exact ⟨_,_,provider (path:=path) origin at_ live located,.group .same change⟩
    obtain ⟨more,done⟩ := ih child
    exact ⟨List.forall_mem_cons.mpr ⟨⟨initial,child⟩,more⟩,done⟩

open Vive.Surface.Frame.FamilyFragment.Body (align)

structure Trail (texts : Texts) (path : String) (addr : Address) (row : ExpandedRow) : Prop where
  root : ∃ raw edits, Original texts path raw ∧ Fragment.Adapted raw addr.root edits
  hops : ∀ x ∈ addr.hops, Linked texts path x
  leaf : Displayed texts path addr.leaf
  placement : row = align addr.leaf addr.indent

theorem Trail.final (h : Trail texts path addr row) : Placed texts path row := by
  exact ⟨_,_,h.leaf,h.placement⟩

theorem reached (hit : Reached file src deps i a row codes) (member : (file.getD "<source>",src) ∈ texts)
    (imports : Scope texts deps) : Trail texts (file.getD "<source>") a row := by
  obtain ⟨p,lines,events,_,doc,at_,chain⟩ := hit.start
  have defs := layers doc.scope member imports
  obtain ⟨raw,edits,pos,change⟩ := at_
  obtain ⟨_,e,_,_,eq,_,index⟩ := pos
  obtain ⟨_,_,live,phase⟩ := doc.event (e:=e) (by rw [eq]; simp)
  have origin := step phase live defs member doc.input _ (List.mem_of_getElem? index)
  obtain ⟨hops,finish⟩ := successors chain defs ⟨raw,_,origin,.group .same change⟩
  exact ⟨⟨raw,edits,origin,change⟩,hops,finish,hit.last⟩

theorem Scope.lines (defs : Scope texts deps) : Lines.Providers deps := by
  intro n d hit
  obtain ⟨_,_,_,source⟩ := defs _ _ hit
  exact Lines.definition source

theorem address {i : Nat} (src : expandFrame file text deps codes = .ok (some e))
    (member : (file.getD "<source>",text) ∈ texts) (imports : Scope texts deps) (idx : (all e.source)[i]? = some line)
    (books : Lines.Projection.Books codes := by exact Lines.Projection.init) :
    ∃ addr r, Reached file text deps i addr r codes ∧ r.text = line.slice.toString ∧ e.site? line.number = some r.origin ∧
      Trail texts (file.getD "<source>") addr r := by
  obtain ⟨addr,r,hit,same,site⟩ := Lines.address imports.lines src idx books
  exact ⟨addr,r,hit,same,site,reached hit member imports⟩

theorem standalone {i : Nat} (src : expandFrame file text {} = .ok (some e)) (idx : (all e.source)[i]? = some line) :
    let path := file.getD "<source>"
    ∃ addr r, Reached file text {} i addr r ∧ r.text = line.slice.toString ∧ e.site? line.number = some r.origin ∧
      Trail [(path,text)] path addr r :=
  address src (by simp) empty idx

end Authorship

end ViveProofs.Parser.Family
