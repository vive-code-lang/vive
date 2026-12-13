-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Files
import ViveProofs.Parser.Layout.Retained.Pending

/-! Logical sources returned by the whole-program file catalog are
    tied to a checked worker at its defining file. The retained text
    supplies the declaration and the scoped body. -/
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
  Captured snapshot file proc (fun _ => s.environment.codes) s.resolve s

theorem Captured.atWorker (h : Captured snapshot file proc codes resolve worker) (same : bare worker = bare s) :
    FromText snapshot file proc s := by
  obtain ⟨line,header,parent,key,origin,route⟩ := h
  rw [same] at route
  have names : s.resolve = resolve := route.scope.2.trans origin.names
  have families : s.environment.codes = codes header := route.scope.1.trans origin.families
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

abbrev SnapshotReader := FramedText → String → String → Frame.Source → Prop

theorem payload (h : LogicalSource.find (LogicalSource.prepare schemas env file snap) target resolve = .ok (some (.framed worker)))
    (same : bare worker = bare s) : FromText snap file target.name s := by
  obtain ⟨_,eq,origin⟩ := lookup h
  cases eq
  exact origin.atWorker same

def FileBody (files : Vive.Source.Files) (file proc : String) (s : Frame.Source) :=
  ∃ text, files.texts.lookup file = some text ∧ FromText (snapshot files file text) file proc s

theorem document_source {prepare : String → α → β} (found : (indexDocuments inputs prepare)[file]? = some doc) :
    ∃ text, inputs.lookup file = some text ∧ (file,text) ∈ inputs ∧ doc.get = prepare file text := by
  rw [indexDocuments,Vive.Analysis.Associations.lookup_indexBy] at found
  obtain ⟨⟨path,text⟩,hit,rfl⟩ := Option.map_eq_some'.mp found
  have same : path = file := by simpa using List.find?_some hit
  subst path
  refine ⟨text,?_,List.mem_of_find?_eq_some hit,rfl⟩
  rw [← Vive.Analysis.Associations.lookup_table]
  exact (Vive.Analysis.Associations.lookup_indexBy Prod.fst Prod.snd inputs file).trans (by rw [hit]; rfl)

theorem file_frame (ok : (fileCatalog files p).lookup n = .ok (some (.framed s))) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ (Synthetic s ∨ ∃ proc, Requested n s proc ∧ FileBody files q.decl.origin proc s) := by
  unfold fileCatalog FileSource.catalog at ok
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
  rcases projection_origin cell with synthetic | ⟨proc,lookup,worker,name,same,origin,body⟩
  · exact ⟨q,member,rfl,.inl synthetic⟩
  refine ⟨q,member,rfl,.inr ⟨proc.name,name,?_⟩⟩
  rw [←origin]
  split at body
  · rename_i doc found
    obtain ⟨entry,lookup,prepared⟩ := Option.bind_eq_some.mp found
    obtain ⟨text,retained,_,made⟩ := document_source lookup
    rw [made] at prepared
    split at prepared
    · cases prepared
    cases prepared
    exact ⟨text,retained,payload body same⟩
  · cases body

theorem file_origin (ok : (fileCatalog files p).lookup n = .ok (some (.framed s))) (logical : Logical s) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ proc, Requested n s proc ∧ FileBody files q.decl.origin proc s := by
  obtain ⟨q,mem,key,origin⟩ := file_frame ok
  rcases origin with generated | ⟨proc,asked,entry⟩
  · simp [Logical,generated.physical] at logical
  exact ⟨q,mem,key,proc,asked,entry⟩

end ViveProofs.Parser.Layout.Retained
