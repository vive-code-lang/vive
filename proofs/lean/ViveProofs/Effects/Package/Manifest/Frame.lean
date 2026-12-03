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

private def page (m : Interface) := ((m.package,m.name),m.order,m.members,m.forwards)

private theorem page_eq (h : page out = page m) : Extends m [] out := by
  obtain ⟨addr,h⟩ := Prod.mk.inj h
  obtain ⟨order,h⟩ := Prod.mk.inj h
  obtain ⟨members,forwards⟩ := Prod.mk.inj h
  exact Catalog.untouched addr order (fun _ => by rw [Catalog.lookup,members,forwards]; rfl)

private theorem note : page (Interface.noteProcedure m name path site private_) = page m := by
  unfold Interface.noteProcedure
  split <;> rfl

private theorem loop {act : α → β → Id (ForInStep β)} {xs : List α} {init : β} (project : β → γ)
    (step : ∀ x b, ∃ a, act x b = .yield a ∧ project a = project b) : project (forIn xs init act) = project init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨z,next,same⟩ := step x init
    rw [List.forIn_cons,next]
    exact ih.trans same

private abbrev State := MProd (List (String × Nat)) Interface

theorem core_names (m : Interface) (disk : String) (headers : Frame.Callables) : Extends m [] (coreNames m disk headers).1 := by
  apply page_eq
  unfold coreNames
  dsimp only [Id.run,bind,pure]
  change page (forIn headers.hidden _ _ : Id Interface) = _
  rw [HashMap.forIn_eq_forIn_toList,loop page]
  · change (fun s : State => page s.snd) (forIn headers.own _ _ : Id State) = _
    rw [HashMap.forIn_eq_forIn_toList]
    apply loop (init := (⟨[],m⟩ : State)) (fun s => page s.snd)
    rintro ⟨n,c⟩ st
    dsimp only
    repeat' first | split | (refine ⟨_,rfl,?_⟩; rfl)
  · rintro ⟨n,l⟩ st
    exact ⟨_,rfl,note⟩

end ViveProofs.Effects.Package.Manifest
