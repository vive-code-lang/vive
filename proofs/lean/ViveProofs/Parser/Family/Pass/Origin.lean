-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Document
import ViveProofs.Parser.Family.Pass.Groups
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
open Output (NamedRow SelectedRow Located)

theorem Document.elected {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) :
    p.families.lookup? name = some d ↔ Scope.Resolved files path text name d :=
  Scope.resolved_iff loaded (Scope.layers_iff.mpr h.scope)

private theorem Step.named (h : Step path lines mask fs s e t) (pick : e.cause = .instance_ u) :
    Declared.Document (Declared.UseSpec fs false) path (Vive.Surface.Frame.FamilyBody.group lines e.first).2 (e.first+1) u ∧
      Output.Named u {line := e.first+1} e.rows := by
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
    Declared.Document (Declared.UseSpec p.families false) path (Vive.Surface.Frame.FamilyBody.group lines e.first).2 (e.first+1) u ∧
      Scope.Resolved files path text u.name u.family ∧ Output.Named u {line := e.first+1} e.rows := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  obtain ⟨call,rows⟩ := step.named pick
  exact ⟨call,(h.elected loaded).mp call.root,rows⟩

theorem Document.repeated {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) (at_ : e ∈ es) (pick : e.cause = .repeated u) :
    Declared.Document (Declared.UseSpec p.families false) path (Vive.Surface.Frame.FamilyBody.group lines e.first).2 (e.first+1) u ∧
      Scope.Resolved files path text u.name u.family ∧ ∃ scope, Composed.Expanded scope path p.families u {line := e.first+1} e.rows := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  cases step <;> cases pick
  rename_i call _ made
  exact ⟨call,(h.elected loaded).mp call.root,_,made⟩

theorem Document.provider {files : Vive.Source.Files}
    (h : Document path text deps p lines es last codes)
    (loaded : Scope.Imports files path deps) (stored : (path,text) ∈ files.texts)
    (at_ : e ∈ es) (pick : e.cause = .instance_ u) :
    ∃ src, (u.family.file,src) ∈ files.texts ∧ (∃ key, Origin u.family.file src key u.family) ∧
      Output.Named u {line := e.first+1} e.rows ∧
      ∀ j, (live : j < u.family.body.size) → ∃ r, e.rows[j+1]? = some r ∧
        NamedRow u "" (some {line := e.first+1}) j r ∧ Located src u.family.body[j] (site u.family j u.keys (some u.bindings)) r := by
  obtain ⟨_,chosen,rows⟩ := h.named loaded at_ pick
  obtain ⟨src,mem,origin,all⟩ := rows.provider chosen stored
  exact ⟨src,mem,origin,rows,all⟩

theorem Document.copied (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (pick : e.cause = .selection b) :
    Block path lines e.first b ∧ Output.Selection path b e.rows := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  cases step <;> cases pick
  exact ⟨Iteration.flat (by assumption),by assumption⟩

theorem Document.ordinal (h : Document path text deps p lines es last codes) (at_ : e ∈ es)
    (pick : e.cause = .selection b) (hit : e.rows[k]? = some r) :
    Output.Boundary b r ∨ ∃ i j, ∃ (hi : i < b.family.rows.size) (hj : j < b.body.rows.size), k = i*Output.width b+1+j ∧
      SelectedRow path b b.family.rows[i] j r ∧ Located text b.body.rows[j] (Output.selectedSite b b.family.rows[i] j) r := by
  obtain ⟨region,rows⟩ := h.copied at_ pick
  exact rows.source region h.input hit

theorem Document.lookup (h : Document path text deps p lines es last codes) (at_ : e ∈ es) (pick : e.cause = .lookup rs) :
    Lookup.Expansion (Lookup.block path lines e.first) rs ∧ e.rows = rs.map (original (e.first+1)) := by
  obtain ⟨_,_,_,step⟩ := h.event at_
  exact step.generated pick

end Pass

end ViveProofs.Parser.Family
