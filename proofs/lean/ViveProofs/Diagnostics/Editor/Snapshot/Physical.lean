-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Roots
import ViveProofs.Diagnostics.Editor.Buffers
import Vive.Compiler.Load

/-! A successful physical editor validation checks the actual program from the overlay-respecting loader. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open Vive.Editor
open _root_.System (FilePath)
open Vive.Core (Checked)

theorem Loaded.overlay (h : Loaded (lookup tab.toList) choices dir paths texts) : Loaded tab choices dir paths texts := by
  refine ⟨?_,h.unique,h.requested⟩
  intro x mem value found
  exact h.consistent x mem _ (Buffers.restored tab found)

/-- A checked Core result constructed from the file loader actually
    used by the editor, with unique physical documents and buffer
    precedence throughout its import closure. -/
structure Accepted (doc : Document) (tab : Table) where
  frames : Std.HashMap String Vive.Surface.Frame.Pending
  initial : IO.RealWorld
  files : Files
  final_ : IO.RealWorld
  load : Returned (Vive.Source.loadRoots [doc.path] tab.toList (frames := frames)) initial files final_
  directory : FilePath
  ready : Loaded tab {} directory [doc.path] files.texts
  program : Checked
  admission : Vive.Compiler.fromFiles files = .ok program

theorem Accepted.buffer {s : Server} (h : Accepted doc s.texts) (key : String) (active : s.docs[key]? = some f)
    (captured : (key,value) ∈ h.files.texts) : value = f.index.doc.map.source :=
  h.ready.consistent _ captured _ (Buffers.active active)

theorem Accepted.root (h : Accepted doc tab) :
    ∃ u key v text, Returned (Vive.Surface.ModuleGraph.overlayPath (h.directory / FilePath.mk doc.path)) u key v ∧
      (key.toString,text) ∈ h.files.texts ∧ provided tab key.toString text := by
  obtain ⟨path,⟨a,real,b,lookup_,orig⟩,present⟩ := h.ready.requested _ List.mem_cons_self
  simp [choose] at orig
  cases orig
  obtain ⟨text,mem⟩ := has_iff.mp present
  exact ⟨_,_,_,_,lookup_,mem,h.ready.consistent _ mem⟩

private theorem finish (a : Returned (Vive.Source.loadRoots [doc.path] tab.toList (frames := frames)) u files v)
    (read : files.modules = .ok units) (parse : Vive.Frontend.declarations units = .ok ds)
    (checked : Vive.Core.check ds.program = .ok output) : Nonempty (Accepted doc tab) := by
  obtain ⟨dir,start,_,input⟩ := loadRoots a
  refine ⟨⟨_,_,_,_,a,_,input.overlay,output,?_⟩⟩
  simp [Vive.Compiler.fromFiles,Vive.Compiler.check,read,parse,checked,bind,Except.bind,pure,Except.pure]

theorem physical (run : Returned (Vive.Editor.physical doc tab graph) u idx v) (admitted : idx.error = none) :
    Nonempty (Accepted doc tab) := by
  unfold Vive.Editor.physical at run
  cases graph <;> simp only [proceed] at run
  case' some graph =>
    obtain ⟨⟨_,places,values⟩,_,_,run⟩ := then_.mp run
    simp only [proceed] at run
  all_goals
    obtain ⟨files,w,roots,run⟩ := then_.mp run
    obtain ⟨infos,_,_,run⟩ := then_.mp run
    split at run
    · cases (given.mp run).1; contradiction
    rename_i units read
    split at run
    · cases (given.mp run).1; contradiction
    rename_i ds parse
    split at run
    · cases (given.mp run).1; contradiction
    rename_i result check
    exact finish roots read parse check

end Capture

end ViveProofs.Diagnostics.Editor
