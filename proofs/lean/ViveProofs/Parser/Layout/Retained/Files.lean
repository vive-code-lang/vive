-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Files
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

def Payload (snap : FramedText) (file proc : String) (s : Frame.Source) :=
  FromText snap file proc s ∨ Embedded snap file proc s

theorem Payload.logical (claim : Payload snap file proc s) (logical : Logical s) : FromText snap file proc s := by
  rcases claim with yes | physical
  · exact yes
  · simp [Logical,physical.physical] at logical

theorem payload (h : directSource (LogicalSource.prepare schemas env file snap) target resolve = .ok (some (.framed worker)))
    (same : bare worker = bare s) : Payload snap file target.name s := by
  rcases direct_origin h with h | h
  · exact .inl (h.atWorker same)
  · right
    unfold Embedded at h ⊢
    rw [same] at h
    exact h

def FileEntry (read : SnapshotReader) (files : Vive.Source.Files) (file proc : String) (s : Frame.Source) :=
  (∃ text, files.texts.lookup file = some text ∧ read (snapshot files file text) file proc s) ∨
    (∃ unit, files.frames[file]? = some unit ∧ Registered unit file proc s)

abbrev FileBody := FileEntry FromText
abbrev FileFrame := FileEntry Payload

theorem document_source {prepare : String → α → β} (found : (indexDocuments inputs prepare)[file]? = some doc) :
    ∃ text, inputs.lookup file = some text ∧ (file,text) ∈ inputs ∧ doc.get = prepare file text := by
  induction inputs with
  | nil => simp [indexDocuments] at found
  | cons head tail ih =>
    rcases head with ⟨path,text⟩
    simp only [indexDocuments,List.foldr_cons,Std.HashMap.getElem?_insert,beq_iff_eq] at found
    by_cases same : path = file
    · subst path
      simp only [↓reduceIte,Option.some.injEq] at found
      subst doc
      exact ⟨text,by simp [List.lookup],by simp,rfl⟩
    · rw [if_neg same] at found
      obtain ⟨source,read,mem,made⟩ := ih found
      have other : (file == path) = false := by simpa using Ne.symm same
      exact ⟨source,by simpa [List.lookup,other] using read,List.mem_cons_of_mem _ mem,made⟩

theorem file_frame (ok : (fileCatalog files p).lookup n = .ok (some (.framed s))) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ (Synthetic s ∨ ∃ proc, Requested n s proc ∧ FileFrame files q.decl.origin proc s) := by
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
  · obtain ⟨_,_,body⟩ := bind_ok body
    split at body <;> cases body
  obtain ⟨_,_,body⟩ := bind_ok body
  split at body
  · rename_i doc found
    obtain ⟨unit,_,mem,made⟩ := document_source found
    rw [made] at body
    dsimp only at body
    obtain ⟨reader,mapped,body⟩ := bind_ok body
    unfold Except.map at mapped
    split at mapped <;> cases mapped
    obtain ⟨authored,hit,body⟩ := bind_ok body
    cases authored with
    | some a =>
      cases body
      exact .inr ⟨unit,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,(registered hit).atWorker same⟩
    | none =>
      obtain ⟨_,_,body⟩ := bind_ok body
      obtain ⟨_,_,body⟩ := bind_ok body
      split at body <;> cases body
  obtain ⟨_,_,body⟩ := bind_ok body
  split at body
  · rename_i doc found
    obtain ⟨entry,lookup,prepared⟩ := Option.bind_eq_some.mp found
    obtain ⟨text,retained,_,made⟩ := document_source lookup
    rw [made] at prepared
    split at prepared
    · cases prepared
    cases prepared
    exact .inl ⟨text,retained,payload body same⟩
  · cases body

theorem file_origin (ok : (fileCatalog files p).lookup n = .ok (some (.framed s))) (logical : Logical s) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ proc, Requested n s proc ∧ FileBody files q.decl.origin proc s := by
  obtain ⟨q,mem,key,origin⟩ := file_frame ok
  rcases origin with generated | ⟨proc,asked,entry⟩
  · simp [Logical,generated.physical] at logical
  refine ⟨q,mem,key,proc,asked,?_⟩
  rcases entry with ⟨text,read,source⟩ | pending
  · exact .inl ⟨text,read,source.logical logical⟩
  · exact .inr pending

end ViveProofs.Parser.Layout.Retained
