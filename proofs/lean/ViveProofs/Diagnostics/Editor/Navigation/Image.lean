-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Frames
import ViveProofs.Diagnostics.Editor.State.Project

/-! A typed package use belongs to a checked function in the selected source image and exact disk member. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Compiler.Package (Admitted)
open Vive.Surface.Package (SourceIndex InputFile)
open Vive.Surface (ParsedModule)

/-- A checked logical unit associated with the canonical client document. -/
structure AuthoredFile (spec : PackageInput) (img : PackageImage) (doc : Document) (info : SourceIndex) (path : String) where
  unit : InputFile
  parsed : ParsedModule
  member : unit ∈ info.units
  syntax_ : unit.parsed = some parsed
  disk : path = unit.disk
  canonical : Project.documentAt spec.request img doc.path unit.disk
  text : unit.contents = doc.map.source

theorem selected_file {spec : PackageInput} (h : Project.sourceUnit? spec.request img doc idx = some unit)
    (syntax_ : unit.parsed = some parsed) (disk : path = unit.disk) : Nonempty (AuthoredFile spec img doc idx path) := by
  have mem := Array.mem_of_find?_eq_some h
  have matching := Array.find?_some h
  simp only [Bool.and_eq_true,beq_iff_eq] at matching
  exact ⟨⟨unit,parsed,mem,syntax_,disk,matching.1.2,matching.2⟩⟩

def units (path : String) (info : SourceIndex) := info.functions.filter (·.path == path)

def sourceAt (spec : PackageInput) (img : PackageImage) (a : Admitted) (d : Document) (p : Pos) (sym : Symbol) :=
  ∃ info, a.sources.index? = some info ∧ ∃ fn ∈ info.functions,
    Nonempty (AuthoredFile spec img d info fn.path) ∧ Nonempty (Bound d fn p sym)

private theorem absent {i : Index} (hit : lookup p sym i) (eq : sites i = sites {doc := d}) : False := by
  rw [lookup,(Prod.mk.inj eq).2] at hit
  simp at hit

private theorem included {spec : PackageInput} {a : Admitted} {i : Index} (h : a.sources.index? = some info)
    (unit_ : Project.sourceUnit? spec.request img d info = some u) (syntax_ : u.parsed = some parsed)
    (hit : lookup p sym (i.scalarLocals (units u.disk info))) (eq : sites i = sites {doc := d}) : sourceAt spec img a d p sym := by
  rcases scalarLocals hit with prior | ⟨fn,mem,comes⟩
  · exact (absent prior eq).elim
  · have typed : i.doc = d := (Prod.mk.inj eq).1
    simp [units] at mem
    exact ⟨info,h,fn,mem.1,selected_file unit_ syntax_ mem.2,typed ▸ comes⟩

private theorem step (i : Index) : (ForInStep.yield i).value = i := rfl
private theorem rebound (i : Index) (bs : Array Binding) : sites {i with locals := bs} = sites i := rfl
private theorem added (i : Index) : sites (i.add k s) = sites i := rfl
private theorem full {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, sites (f a s).run.value = sites s)
    (base : sites start = t) : sites (forIn xs start f).run = t :=
  (keeps stay).trans base

private theorem primary (doc : Document) : sites (Project.frameIndex doc spec img deps a file) = sites {doc} :=
  congrArg (fun v : State.Anchors => (v.doc,v.uses)) (State.frame_index doc)

theorem image (doc : Document) (hit : lookup p sym (Project.index doc spec img deps a)) : sourceAt spec img a doc p sym := by
  unfold Project.index at hit
  simp only [bind,pure,Id.instMonad,Id.run,←Array.forIn_toList] at hit
  split at hit
  · rename_i info source
    split at hit
    · rename_i unit disk
      split at hit
      · rename_i parsed valid
        refine included source disk valid hit ?_
        apply full _ ((rebound _ _).trans (primary doc))
        intro d idx
        simp only [Id.run]
        split <;> simp only [added,Navigation.noted,step]
      · exact (absent hit (primary doc)).elim
    · exact (absent hit (primary doc)).elim
  · exact (absent hit (primary doc)).elim

def Packaged (project : Project) (doc : Document) (p : Pos) (sym : Symbol) :=
  ∃ spec ∈ project.packages, ∃ img a, project.images[spec.request.identity]? = some (.ok img) ∧ img.admitted = some a ∧
    img.docs.toList.any (·.2.path == doc.path) ∧ sourceAt spec img a doc p sym

theorem package {project : Project} (read : project.index? doc = some idx) (hit : lookup p sym idx) : Packaged project doc p sym := by
  cases State.assigned read with
  | error => simp [lookup] at hit
  | source member src ok owns => exact ⟨_,member,_,_,src,ok,owns,image doc hit⟩


end Navigation

end ViveProofs.Diagnostics.Editor
