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
  intro x mem
  exact (h.received x mem).congr (Buffers.restored_eq tab x.1)

/-- A checked Core result constructed from the file loader actually
    used by the editor, with unique physical documents and buffer
    precedence throughout its import closure. -/
structure Accepted (doc : Document) (tab : Table) (library? : Option FilePath := none) where
  providers : List FilePath
  graph : Option Vive.Surface.ModuleGraph
  values : Option Vive.Surface.Frontend
  initial : IO.RealWorld
  files : Files
  final_ : IO.RealWorld
  selection : ∃ u, Returned (Vive.Surface.ModuleGraph.providerPaths library?.toList tab) u providers initial
  load : Returned (Vive.Source.loadEntry doc.path tab.toList graph providers) initial (files,values) final_
  directory : FilePath
  ready : Loaded tab {} directory [doc.path] files.texts
  program : Checked
  admission : Vive.Compiler.fromFiles files = .ok program

theorem Accepted.buffer {s : Server} (h : Accepted doc s.texts library?) (key : String) (active : s.docs[key]? = some f)
    (captured : (key,value) ∈ h.files.texts) : value = f.index.doc.map.source :=
  h.ready.consistent _ captured _ (Buffers.active active)

theorem Accepted.root (h : Accepted doc tab library?) :
    ∃ u key v text, Returned (Vive.Surface.ModuleGraph.overlayPath (h.directory / FilePath.mk doc.path)) u key v ∧
      (key.toString,text) ∈ h.files.texts ∧ provided tab key.toString text := by
  obtain ⟨path,⟨a,real,b,lookup_,orig⟩,present⟩ := h.ready.requested _ List.mem_cons_self
  simp [choose] at orig
  cases orig
  obtain ⟨text,mem⟩ := has_iff.mp present
  exact ⟨_,_,_,_,lookup_,mem,h.ready.consistent _ mem⟩

private theorem finish {library? : Option FilePath}
    (selected : Returned (Vive.Surface.ModuleGraph.providerPaths library?.toList tab) start providers u)
    (a : Returned (Vive.Source.loadEntry doc.path tab.toList graph providers) u (files,values) v)
    (read : files.modules = .ok units) (parse : Vive.Frontend.declarations units = .ok ds)
    (checked : Vive.Core.check ds.program = .ok output) : Nonempty (Accepted doc tab library?) := by
  obtain ⟨dir,_,_,input⟩ := (loadEntry a).1
  refine ⟨⟨providers,_,_,_,_,_,⟨_,selected⟩,a,_,input.overlay,output,?_⟩⟩
  simp [Vive.Compiler.fromFiles,Vive.Compiler.check,read,parse,checked,bind,Except.bind,pure,Except.pure]

theorem physical (run : Returned (Vive.Editor.physical doc tab graph library?) u idx v) (admitted : idx.error = none) :
    Nonempty (Accepted doc tab library?) := by
  unfold Vive.Editor.physical at run
  obtain ⟨providers,_,selected,run⟩ := then_.mp run
  obtain ⟨⟨files,values⟩,_,roots,run⟩ := then_.mp run
  simp only [proceed] at run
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
  exact finish selected roots read parse check

end Capture

end ViveProofs.Diagnostics.Editor
