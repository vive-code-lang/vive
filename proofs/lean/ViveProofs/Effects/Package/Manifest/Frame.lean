-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest.Declarations
import ViveProofs.Effects.Package.Collection

/-! Physical frame declarations annotate names and sites while
    preserving the shared procedure catalog. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface
open Vive.Surface.Package
open Catalog (Extends)
open Std (HashMap)

private theorem note : Extends m [] (Interface.noteProcedure m name path site private_) := by
  unfold Interface.noteProcedure
  split <;> exact Catalog.untouched rfl rfl (fun _ => rfl) id

private theorem imported (m : Interface) (k) :
    Extends m [] {m with core := m.core.insert k (memberName m.package m.name k)} := by
  refine Catalog.untouched rfl rfl (fun _ => rfl) ?_
  intro valid
  refine ⟨?_,valid.2⟩
  intro n v hit
  simp only [HashMap.getElem?_insert] at hit
  split at hit
  · rename_i eq
    cases eq_of_beq eq
    exact (Option.some.inj hit).symm
  · exact valid.1 n v hit

private theorem loop {act : α → β → Id (ForInStep β)} {xs : List α} {init : β} (project : β → Interface)
    (step : ∀ x b, ∃ a, act x b = .yield a ∧ Extends (project b) [] (project a)) :
    Extends (project init) [] (project (forIn xs init act)) := by
  induction xs generalizing init with
  | nil => exact .refl _
  | cons x xs ih =>
    obtain ⟨z,next,same⟩ := step x init
    rw [List.forIn_cons,next]
    exact same.append ih

private abbrev State := MProd (List (String × Nat)) Interface

private theorem hidden {act : α → Interface → Id (ForInStep Interface)} {xs : List α}
    (prev : Extends m [] prior) (step : ∀ x b, ∃ a, act x b = .yield a ∧ Extends b [] a) :
    Extends m [] (forIn xs prior act) := prev.append (loop id step)

theorem core_names (m : Interface) (disk : String) (headers : Frame.Callables) : Extends m [] (coreNames m disk headers).1 := by
  unfold coreNames
  dsimp only [Id.run,bind,pure]
  change Extends m [] (forIn headers.hidden _ _ : Id Interface)
  rw [HashMap.forIn_eq_forIn_toList]
  apply hidden
  · change Extends m [] (forIn headers.own _ _ : Id State).snd
    rw [HashMap.forIn_eq_forIn_toList]
    apply loop (init := (⟨[],m⟩ : State)) (fun s => s.snd)
    rintro ⟨n,c⟩ st
    dsimp only
    split
    · exact ⟨_,rfl,.refl _⟩
    split
    · exact ⟨_,rfl,.refl _⟩
    · exact ⟨_,rfl,note.append (imported _ _)⟩
  · rintro ⟨n,l⟩ st
    exact ⟨_,rfl,note⟩

end ViveProofs.Effects.Package.Manifest
