-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Publication
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Round

/-! Every valid package image in a refreshed project comes from a listed manifest input, including skipped rechecks and retained snapshots. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Returned
open Packages.Loader (Overlay)

abbrev Image := Except String PackageImage
abbrev Table := Std.HashMap String Image

def Installed (pkgs : Array PackageInput) (key : String) (img : PackageImage) :=
  ∃ spec ∈ pkgs, spec.request.identity = key ∧ Publication spec img

def Inventory (pkgs : Array PackageInput) (images : Table) :=
  ∀ (key : String) (img : PackageImage), images[key]? = some (.ok img) → Installed pkgs key img

def Admissible (p : Project) := Inventory p.packages p.images

theorem empty_images (got : Returned (Project.load args) u p v) : p.images = {} := by
  unfold Project.load at got
  repeat' first
    | obtain ⟨_,_,_,got⟩ := then_.mp got
    | (cases (given.mp got).1; rfl)
    | split at got
    | simp only [abort,impossible] at got

theorem loaded (got : Returned (Project.load args) u p v) : Admissible p := by
  simp [Admissible,Inventory,empty_images got]

private theorem Inventory.previous (ok : Inventory xs images) (key : String) : Saved (images[key]?.bind Except.toOption) := by
  intro img prior
  obtain ⟨val,hit,opts⟩ := Option.bind_eq_some.mp prior
  cases val <;> cases opts
  obtain ⟨spec,_,_,used⟩ := ok _ _ hit
  exact used.documents

private theorem Inventory.extended {r : Image} (ok : Inventory xs images) (found : spec ∈ xs)
    (good : ∀ img, r = .ok img → Publication spec img) : Inventory xs (images.insert spec.request.identity r) := by
  intro k v lookup
  rw [Std.HashMap.getElem?_insert] at lookup
  split at lookup
  · rename_i eq
    exact ⟨spec,found,eq_of_beq eq,good _ (Option.some.inj lookup)⟩
  · exact ok _ _ lookup

theorem Admissible.refresh (before_ : Admissible p) (ok : Returned (p.refresh texts changed) u out v) :
    out.packages = p.packages ∧ Admissible out := by
  have add : Refresh.Preserves (Inventory p.packages) texts p.packages.toList := by
    intro spec mem images start result stop known step
    apply known.extended (Array.mem_toList.mp mem)
    intro img eq
    cases step with
    | produced _ read =>
      cases Except.ok.inj eq
      exact published (known.previous spec.request.identity) read
    | rejected => cases eq
    | blocked => cases eq
  obtain ⟨same,installed⟩ := Refresh.maintains ok before_ add
  exact ⟨same,by rwa [Admissible,same]⟩

end Projects

end ViveProofs.Diagnostics.Editor
