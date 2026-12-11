-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Document
import ViveProofs.Parser.Family.Lookup.Checked
import ViveProofs.Parser.Family.Output.Source

/-! Project a retained event to its branch-specific source proof.
    The emission keeps the selected template or static table and
    all its member positions in the physical source. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass
open Collection (Origin site)
open Codes.Lookup (Certificate)
open Output (NamedRow SelectedRow Located)

theorem Document.elected {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) :
    p.families.lookup? name = some d ↔ Scope.Resolved files path text name d :=
  Scope.resolved_iff loaded (Scope.layers_iff.mpr h.scope)

private theorem Step.named (h : Step path lines mask fs s e t) (pick : e.cause = .instance_ u) :
    Declared.Document (Declared.UseSpec fs false) path lines[e.first]! (e.first+1) u ∧
      Output.Named u (e.first+1) s.output.arithmetic e.rows := by
  cases h <;> cases pick
  exact ⟨by assumption,by assumption⟩

private theorem Step.generated (h : Step path lines mask fs s e t) (pick : e.cause = .lookup rs) :
    Lookup.Expansion (Lookup.block path lines e.first) rs ∧ e.rows = rs.map (original (e.first+1)) := by
  cases h <;> cases pick
  exact ⟨by assumption,rfl⟩

theorem Document.direct (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (same : ¬e.cause.changed) :
    e.rows = [copy lines e.first] := by
  obtain ⟨_,_,_,hit⟩ := h.event at_
  cases hit <;> first | rfl | exact (same rfl).elim

theorem Document.named {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) (at_ : e ∈ es) (pick : e.cause = .instance_ u) :
    Declared.Document (Declared.UseSpec p.families false) path lines[e.first]! (e.first+1) u ∧
      Scope.Resolved files path text u.name u.family ∧ ∃ mode, Output.Named u (e.first+1) mode e.rows := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  obtain ⟨call,rows⟩ := step.named pick
  exact ⟨call,(h.elected loaded).mp call.resolves.1,_,rows⟩

theorem Document.repeated {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) (at_ : e ∈ es) (pick : e.cause = .repeated u) :
    Declared.Document (Declared.UseSpec p.families false) path lines[e.first]! (e.first+1) u ∧
      Scope.Resolved files path text u.name u.family ∧ ∃ scope mode, Composed.Expanded scope u (e.first+1) mode e.rows := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  cases step <;> cases pick
  rename_i call _ made
  exact ⟨call,(h.elected loaded).mp call.resolves.1,_,_,made⟩

theorem Document.provider {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) (stored : (path,text) ∈ files.texts)
    (at_ : e ∈ es) (pick : e.cause = .instance_ u) :
    ∃ src mode, (u.family.file,src) ∈ files.texts ∧ Origin u.family.file src u.name u.family ∧
      Output.Named u (e.first+1) mode e.rows ∧
      ∀ j, (live : j < u.family.body.size) → ∃ r, e.rows[(Output.marks (e.first+1) mode u.initialMode).length+j]? = some r ∧
        NamedRow u "" j r ∧ Located src u.family.body[j] (site u.family j u.keys) r := by
  obtain ⟨_,chosen,m,rows⟩ := h.named loaded at_ pick
  obtain ⟨src,mem,origin,all⟩ := rows.provider chosen stored
  exact ⟨src,m,mem,origin,rows,all⟩

theorem Document.copied (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (pick : e.cause = .selection b) :
    Block path lines e.first b ∧ ∃ rows prior mode, Output.Selection path b rows ∧
      Output.current prior rows mode ∧ e.rows = rows ++ Output.marks (e.first+1) mode prior := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  cases step <;> cases pick
  rename_i _ emit
  have flow := ‹Output.Flow _ _ _›
  exact ⟨by assumption,_,_,_,emit,flow.2,rfl⟩

theorem Document.ordinal (h : Document path text deps p lines es last codes) (at_ : e ∈ es)
    (pick : e.cause = .selection b) (hit : e.rows[k]? = some r)
    (within : k < b.family.rows.size * b.body.rows.size) :
    ∃ i j, ∃ (hi : i < b.family.rows.size) (hj : j < b.body.rows.size), k = i*b.body.rows.size+j ∧
      SelectedRow path b b.family.rows[i] j r ∧ Located text b.body.rows[j] {number:=b.body.first+j+1} r := by
  obtain ⟨region,_,_,_,rows,_,closed⟩ := h.copied at_ pick
  rw [closed,List.getElem?_append_left (by simpa [Output.Copies.size rows] using within)] at hit
  exact rows.source region h.input hit

theorem Document.lookup (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (pick : e.cause = .lookup rs) :
    Lookup.Expansion (Lookup.block path lines e.first) rs ∧ e.rows = rs.map (original (e.first+1)) := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  exact step.generated pick

theorem Document.worker (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (pick : e.cause = .lookup rs)
    (cert : Certificate files root) (same : Lookup.block path lines e.first = cert.source.doc) :
    ∃ keys, Lookup.Built cert rs keys := by
  obtain ⟨exp,_⟩ := h.lookup at_ pick
  rw [same] at exp
  exact (Lookup.built_iff cert).mp exp

end Pass

end ViveProofs.Parser.Family
