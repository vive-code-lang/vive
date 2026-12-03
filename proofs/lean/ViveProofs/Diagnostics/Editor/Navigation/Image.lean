-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Frames
import ViveProofs.Diagnostics.Editor.State.Project

/-! A typed package use belongs to a checked function in the selected source image and exact disk member. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Compiler.Package (Admitted)
open Vive.Surface.Package (SourceIndex)

def disk (spec : PackageInput) (d : Document) := d.path.drop (spec.request.directory.length+1)

def units (spec : PackageInput) (d : Document) (info : SourceIndex) := info.functions.filter (·.path == disk spec d)

def sourceAt (spec : PackageInput) (a : Admitted) (d : Document) (p : Pos) (sym : Symbol) :=
  ∃ info, a.sources.index? = some info ∧ ∃ fn ∈ info.functions, fn.path = disk spec d ∧ Nonempty (Bound d fn p sym)

private theorem absent {i : Index} (hit : lookup p sym i) (eq : sites i = sites {doc := d}) : False := by
  rw [lookup,(Prod.mk.inj eq).2] at hit
  simp at hit

private theorem included {a : Admitted} {i : Index} (h : a.sources.index? = some info)
    (hit : lookup p sym (i.scalarLocals (units spec d info))) (eq : sites i = sites {doc := d}) : sourceAt spec a d p sym := by
  rcases scalarLocals hit with prior | ⟨fn,mem,comes⟩
  · exact (absent prior eq).elim
  · have typed : i.doc = d := (Prod.mk.inj eq).1
    simp [units] at mem
    exact ⟨info,h,fn,mem.1,mem.2,typed ▸ comes⟩

private theorem step (i : Index) : (ForInStep.yield i).value = i := rfl
private theorem added (i : Index) : sites (i.add k s) = sites i := rfl
private theorem full {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, sites (f a s).run.value = sites s)
    (base : sites start = t) : sites (forIn xs start f).run = t :=
  (keeps stay).trans base

private theorem primary (doc : Document) : sites (Project.frameIndex doc spec img deps a file) = sites {doc} :=
  congrArg (fun v : State.Anchors => (v.doc,v.uses)) (State.frame_index doc)

theorem image (doc : Document) (hit : lookup p sym (Project.index doc spec img deps a)) : sourceAt spec a doc p sym := by
  cases source : a.sources.index? <;> simp only [Project.index,source,bind,pure,Id.instMonad,Id.run,←Array.forIn_toList] at hit
  case none => exact (absent hit (primary doc)).elim
  case some info =>
    repeat' first
      | (refine included (spec := spec) (d := doc) source hit ?_; clear hit)
      | split at hit
    all_goals
      repeat' first
        | simp only [added,Navigation.noted,Id.run,primary,step]
        | split
        | apply full <;> intros
        | rfl

def Packaged (project : Project) (doc : Document) (p : Pos) (sym : Symbol) :=
  ∃ spec ∈ project.packages, ∃ img a, project.images[spec.request.identity]? = some (.ok img) ∧ img.admitted = some a ∧
    img.docs.toList.any (·.2.path == doc.path) ∧ sourceAt spec a doc p sym

theorem package {project : Project} (read : project.index? doc = some idx) (hit : lookup p sym idx) : Packaged project doc p sym := by
  cases State.assigned read with
  | error => simp [lookup] at hit
  | source member src ok owns => exact ⟨_,member,_,_,src,ok,owns,image doc hit⟩


end Navigation

end ViveProofs.Diagnostics.Editor
