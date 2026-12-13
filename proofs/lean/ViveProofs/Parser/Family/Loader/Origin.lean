-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Loader.Stored

/-! Every output site in a freshly cached expansion has a
    unique fragment address. All intermediate definitions and
    their lexical column maps come from the original input files. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts FrameSource FrameInterface FamilyMap prepareFrame)
open Vive.Surface.Frame (TypeNames Callables DeclarationFamilies)
open Vive.Core.Result (bind_ok)
namespace Loader
open Vive.Surface.Frame (RowOrigin)
open Fragment (Authored)
open Expansion (Reached)

theorem Stored.addresses_iff (h : Stored files table path text ty p) (generated : p.expansion = some e) :
    e.site? (i+1) = some origin ↔ ∃ addr r,
      Reached (some path) text (table.imports files path) i addr r table.codes ∧ r.origin = origin ∧
        ∀ hop ∈ addr.hops, Authored (table.lexical files) path text hop := by
  obtain ⟨_,read,edit⟩ := h.ready
  rw [edit.expansion] at generated
  rw [read.addresses_iff generated]
  constructor
  · rintro ⟨addr,r,hit,eq⟩
    exact ⟨addr,r,hit,eq,fun _ use => hit.authored h.imports h.present use⟩
  · rintro ⟨addr,r,hit,eq,_⟩; exact ⟨addr,r,hit,eq⟩

def Location (files : Files) (path : String) (p : FrameSource) (i : Nat) (origin : RowOrigin) :=
  ∃ table src ty, Stored files table path src ty p ∧ ∃ addr r,
    Reached (some path) src (table.imports files path) i addr r table.codes ∧ r.origin = origin ∧
      ∀ hop ∈ addr.hops, Authored (table.lexical files) path src hop

theorem Selected.site_iff (h : Selected files path p) (has_ : p.expansion = some e) :
    e.site? (i+1) = some origin ↔ Location files path p i origin := by
  constructor
  · intro hit
    obtain ⟨table,text,ty,stored⟩ := h
    exact ⟨table,text,ty,stored,(stored.addresses_iff has_).mp hit⟩
  · rintro ⟨_,_,_,stored,site⟩
    exact (stored.addresses_iff has_).mpr site

theorem loaded_iff {files : Files} {path : String} (run : files.bindFrameImports focus seed symbol types = .ok result)
    (empty : files.preparedFrames[path]? = none) (installed : result.preparedFrames[path]? = some p)
    (expanded : p.expansion = some e) (backed : SourceBacked files) :
    e.site? (i+1) = some origin ↔ Location files path p i origin :=
  (fresh run empty installed backed).site_iff expanded

end Loader

end ViveProofs.Parser.Family
