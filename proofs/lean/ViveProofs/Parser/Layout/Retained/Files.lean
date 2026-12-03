-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Pending

/-! Logical sources returned by the whole-program file catalog are
    tied to a checked worker at its defining file. Its snapshot is
    either retained text with headers or a prepared mixed module. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core.Result (bind_ok)
open Vive.Surface.Package (FramedText)

theorem Route.scope (h : Route file proc owner worker) :
    worker.environment.codes = owner.environment.codes ∧ worker.resolve = owner.resolve := by
  cases h with
  | direct => exact ⟨rfl,rfl⟩
  | helper helper => cases helper; exact ⟨rfl,rfl⟩

/-- Use the selected source's own family environment and lexical
    resolver, including when the worker has a window projection. -/
abbrev FromText (snapshot : FramedText) (file proc : String) (s : Frame.Source) :=
  Captured snapshot file proc s.environment.codes s.resolve s

theorem Captured.atWorker (h : Captured snapshot file proc codes resolve worker) (same : bare worker = bare s) :
    FromText snapshot file proc s := by
  obtain ⟨line,header,parent,key,origin,route⟩ := h
  rw [same] at route
  have names : s.resolve = resolve := route.scope.2.trans origin.names
  have families : s.environment.codes = codes := route.scope.1.trans origin.families
  unfold FromText
  rw [names,families]
  exact ⟨line,header,parent,key,origin,route⟩

theorem Registered.atWorker (h : Registered unit file proc worker) (same : bare worker = bare s) :
    Registered unit file proc s := by
  unfold Registered at h ⊢
  rw [same] at h
  exact h

def snapshot (files : Vive.Source.Files) (file text : String) : FramedText :=
  .ofFile text (files.preparedFrames.getD file {}) (files.names.getD file {}) (files.frameImports.getD file {}).tables

def FileBody (files : Vive.Source.Files) (file proc : String) (s : Frame.Source) :=
  (∃ text, files.texts.lookup file = some text ∧ FromText (snapshot files file text) file proc s) ∨
    (∃ unit, files.frames[file]? = some unit ∧ Registered unit file proc s)

theorem file_origin (ok : (fileCatalog files p).lookup n = .ok (some (.framed s))) (logical : Logical s) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ proc, Requested n s proc ∧ FileBody files q.decl.origin proc s := by
  unfold fileCatalog at ok
  obtain ⟨q,member,rfl,cell⟩ := catalog_origin ok
  dsimp only at cell
  obtain ⟨provider,_,cell⟩ := bind_ok cell
  split at cell
  · cases cell
  obtain ⟨_,_,cell⟩ := bind_ok cell
  split at cell
  · cases cell
  obtain ⟨_,_,cell⟩ := bind_ok cell
  obtain ⟨slices,_,cell⟩ := bind_ok cell
  obtain ⟨proc,resolve,worker,name,isLogical,same,body⟩ := projection cell logical
  refine ⟨q,member,rfl,proc,name,?_⟩
  split at body
  · obtain ⟨_,_,body⟩ := bind_ok body
    split at body <;> cases body
  obtain ⟨_,_,body⟩ := bind_ok body
  split at body
  · rename_i unit prepared
    obtain ⟨env,_,body⟩ := bind_ok body
    obtain ⟨authored,hit,body⟩ := bind_ok body
    cases authored with
    | some a =>
      cases body
      exact .inr ⟨unit,prepared,(registered hit).atWorker same⟩
    | none =>
      obtain ⟨_,_,body⟩ := bind_ok body
      split at body
      · obtain ⟨_,_,body⟩ := bind_ok body
        split at body <;> cases body
      · cases body
  obtain ⟨_,_,body⟩ := bind_ok body
  split at body
  · rename_i text retained
    split at body
    · cases body
    obtain ⟨_,_,body⟩ := bind_ok body
    exact .inl ⟨text,retained,(direct body isLogical).atWorker same⟩
  · cases body

end ViveProofs.Parser.Layout.Retained
