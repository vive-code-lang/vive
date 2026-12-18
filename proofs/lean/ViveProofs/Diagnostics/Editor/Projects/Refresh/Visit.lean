-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Turn

/-! Production project refresh applies one review per declared package in manifest order. Each review either retains its current image or publishes exactly its gathered result. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

def consider (texts : Overlay) (spec : PackageInput) (t : Table) : IO Image :=
  match gather t spec with
  | .error e => pure (.error e)
  | .ok deps => examined (Project.check spec deps (earlier t spec) texts) (fun e => Project.locate spec.request texts.keys deps e.toString)

def visit (texts : Overlay) (changed : Option String) (spec : PackageInput) (prev : Cache) : IO (ForInStep Cache) := do
  if skip changed spec prev then return .yield prev
  return .yield (update spec prev (← consider texts spec prev.2))

theorem consider_iff : Returned (consider texts spec cache) u result v ↔ Review texts spec cache u result v := by
  unfold consider
  cases h : gather cache spec with
  | error e =>
    rw [given]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .blocked h
    · intro r
      cases r with
      | blocked found => cases Except.error.inj (h.symm.trans found); exact ⟨rfl,rfl⟩
      | produced found _ => cases h.symm.trans found
      | rejected found _ _ => cases h.symm.trans found
  | ok deps => exact attempt h

theorem visit_iff : Returned (visit texts changed spec prev) u move v ↔
    ∃ next_, Change texts changed spec prev u next_ v ∧ move = .yield next_ := by
  constructor
  · intro ok
    unfold visit at ok
    split at ok
    · rename_i quiet
      obtain ⟨rfl,rfl⟩ := given.mp ok
      exact ⟨prev,.retained quiet,rfl⟩
    rename_i due
    simp only [proceed] at ok
    obtain ⟨result,_,read,ok⟩ := then_.mp ok
    obtain ⟨rfl,rfl⟩ := given.mp ok
    exact ⟨_,.inspected due (consider_iff.mp read),rfl⟩
  · rintro ⟨next_,h,rfl⟩
    unfold visit
    cases h with
    | retained quiet => rw [if_pos quiet]; rfl
    | inspected due result =>
      rw [if_neg due]
      simp only [proceed]
      exact then_.mpr ⟨_,_,consider_iff.mpr result,rfl⟩

theorem visits (project : Project) (texts : Overlay) (changed : Option String) :
    project.refresh texts changed = (do
      let state ← forIn project.packages ⟨{},project.images⟩ (visit texts changed)
      return {project with images := state.2}) := by
  unfold Project.refresh
  dsimp only
  congr 2
  funext spec state
  obtain ⟨dirty,images⟩ := state
  have query : List.mapM (fun id => images.getD id (.error ("missing package " ++ id))) spec.dependencies = gather images spec := rfl
  simp only [visit,skip,earlier,consider,update,query,examined,proceed]
  cases gather images spec <;> cases images[spec.request.identity]?.bind Except.toOption <;> dsimp only [Option.any]
  all_goals repeat' first | contradiction | rfl | split

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
