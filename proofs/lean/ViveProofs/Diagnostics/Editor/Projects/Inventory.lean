-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Publication

/-! Every valid package image in a refreshed project comes from a listed manifest input, including skipped rechecks and retained snapshots. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Returned
open Packages.Loader (Overlay)
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

abbrev Image := Except String PackageImage
abbrev Table := Std.HashMap String Image

def Installed (pkgs : Array PackageInput) (key : String) (img : PackageImage) :=
  ∃ spec ∈ pkgs, spec.request.identity = key ∧ Publication spec img

def Inventory (pkgs : Array PackageInput) (images : Table) :=
  ∀ (key : String) (img : PackageImage), images[key]? = some (.ok img) → Installed pkgs key img

def Admissible (p : Project) := Inventory p.packages p.images

theorem loaded (got : Returned (Project.load args) u p v) : Admissible p := by
  unfold Project.load at got
  repeat' first
    | obtain ⟨_,_,_,got⟩ := then_.mp got
    | (cases (given.mp got).1; simp [Admissible,Inventory])
    | split at got
    | simp only [abort,impossible] at got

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

private abbrev Cache := MProd (Std.HashSet String) Table

theorem Admissible.refresh (before_ : Admissible p) (ok : Returned (p.refresh texts changed) u out v) :
    out.packages = p.packages ∧ Admissible out := by
  unfold Project.refresh at ok
  obtain ⟨state,_,loop,ok⟩ := then_.mp ok
  cases (given.mp ok).1
  refine ⟨rfl,?_⟩
  rw [←Array.forIn_toList] at loop
  apply loop_mem loop (fun s : Cache => Inventory p.packages s.2) before_
  rintro spec mem ⟨dirty,images⟩ start move stop good step
  have m := Array.mem_toList.mp mem
  have known := good.previous spec.request.identity
  dsimp only at step
  generalize images[spec.request.identity]?.bind Except.toOption = old at step known
  cases old <;> simp only [proceed] at step
  case' some v =>
    split at step
    · cases (given.mp step).1;exact good
  all_goals
    split at step
    · cases (given.mp step).1
      exact good.extended m (by simp)
    · obtain ⟨result,_,run,end_⟩ := then_.mp step
      cases (given.mp end_).1
      apply good.extended m
      intro img eq
      rw [eq] at run
      rcases caught run with read|⟨_,_,bad⟩
      · obtain ⟨_,_,actual,eq⟩ := then_.mp read
        cases Except.ok.inj (given.mp eq).1
        exact published known actual
      · obtain ⟨_,_,_,bad⟩ := then_.mp bad
        cases (given.mp bad).1

end Projects

end ViveProofs.Diagnostics.Editor
