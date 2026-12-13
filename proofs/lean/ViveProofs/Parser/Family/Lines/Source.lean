-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Expansion
import ViveProofs.Parser.Family.Loader.Origin

/-! The package loader supplies a family inventory from physical
    input files. Every row visited by the header reader in a freshly
    prepared expansion has a unique address, with authored providers
    for each nested fragment and the exact final spelling. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files FrameSource)
open Vive.Source.Rows (all)
open Vive.Surface.Frame (ExpandedRow)
namespace Lines

theorem imported {files : Vive.Source.Files} (table : files.availableFamilies = .ok env) (path : String) :
    Providers (files.templateScopes env {} path) := by
  rintro n d (found|⟨_,_,owner,found⟩)
  · obtain ⟨_,_,_,_,origin⟩ := ((Scope.imported_iff table).mp found).source
    exact definition origin
  · obtain ⟨_,_,_,_,origin⟩ := Scope.defined table owner found
    exact definition origin

end Lines

namespace Loader
open Expansion (Reached Address)
open Lines (Mapped Active Visited)

def From (files : Files) (table : Snapshot) (path text : String) (i : Nat) (addr : Address) (r : ExpandedRow) :=
  Reached (some path) text (table.imports files path) i addr r table.codes ∧ ∀ hop ∈ addr.hops, Fragment.Authored (table.lexical files) path text hop

private theorem authored (h : Stored files table path text ty p) :
    From files table path text i a r ↔ Reached (some path) text (table.imports files path) i a r table.codes :=
  ⟨And.left, fun hit => ⟨hit,fun _ mem => hit.authored h.imports h.present mem⟩⟩

theorem Stored.field_iff (h : Stored files table path text ty p) (loaded : p.expansion = some e) :
    Mapped e i r ↔ ∃ addr, From files table path text i addr r := by
  have src := h.ready.expand.trans (congrArg Except.ok loaded)
  simp only [authored h]
  exact Lines.reached_iff (Lines.imported h.inventory path) src h.books

theorem Stored.visited_iff (h : Stored files table path text ty p) (loaded : p.expansion = some e) :
    Visited e i r ↔ (∃ addr, From files table path text i addr r) ∧ Active e i r := by
  have src := h.ready.expand.trans (congrArg Except.ok loaded)
  simp only [authored h]
  exact Lines.physical_iff (Lines.imported h.inventory path) src h.books

theorem Stored.visits {i : Nat} (h : Stored files table path text ty p) (loaded : p.expansion = some e)
    (indexed : (all e.source)[i]? = some raw) :
    ∃ addr r, From files table path text i addr r ∧ r.text = raw.slice.toString ∧ e.site? raw.number = some r.origin := by
  have src := h.ready.expand.trans (congrArg Except.ok loaded)
  simp only [authored h]
  exact Lines.address (Lines.imported h.inventory path) src indexed h.books

def SourceRow (files : Files) (path : String) (p : FrameSource) (i : Nat) (r : ExpandedRow) :=
  ∃ table src ty addr, Stored files table path src ty p ∧ From files table path src i addr r

theorem Selected.row_iff (h : Selected files path p) (expanded : p.expansion = some e) :
    Mapped e i r ↔ SourceRow files path p i r := by
  constructor
  · intro line
    obtain ⟨_,_,_,stored⟩ := h
    obtain ⟨addr,path_⟩ := (stored.field_iff expanded).mp line
    exact ⟨_,_,_,addr,stored,path_⟩
  · rintro ⟨_,_,_,addr,stored,path_⟩; exact (stored.field_iff expanded).mpr ⟨addr,path_⟩

theorem loaded_row_iff {files : Files} {path : String} (run : files.bindFrameImports focus seed symbol types = .ok result)
    (new : files.preparedFrames[path]? = none) (hit : result.preparedFrames[path]? = some p) (expanded : p.expansion = some e)
    (backed : SourceBacked files) :
    Mapped e i r ↔ SourceRow files path p i r := (fresh run new hit backed).row_iff expanded

theorem loaded_row {files : Files} {path : String} {i : Nat} (run : files.bindFrameImports focus seed symbol types = .ok result)
    (new : files.preparedFrames[path]? = none) (hit : result.preparedFrames[path]? = some p) (expanded : p.expansion = some e)
    (indexed : (all e.source)[i]? = some line)
    (backed : SourceBacked files) :
    ∃ r, SourceRow files path p i r ∧ r.text = line.slice.toString ∧ e.site? line.number = some r.origin := by
  obtain ⟨_,_,_,stored⟩ := fresh run new hit backed
  obtain ⟨addr,r,src,txt,site⟩ := stored.visits expanded indexed
  exact ⟨r,⟨_,_,_,addr,stored,src⟩,txt,site⟩

end Loader

end ViveProofs.Parser.Family
