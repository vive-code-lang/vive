-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Visit

/-! An exact manifest-order trace of project refresh and an induction rule for properties of installed images. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

theorem sequence_iff (xs : List PackageInput) :
    Returned (forIn xs start (visit texts changed)) u state v ↔ Sequence texts changed xs start u state v := by
  induction xs generalizing start u with
  | nil =>
    rw [List.forIn_nil,given]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | cons spec xs ih =>
    rw [List.forIn_cons,then_]
    constructor
    · rintro ⟨m,t,action,tail⟩
      obtain ⟨_,one,rfl⟩ := visit_iff.mp action
      exact .next one ((ih ..).mp tail)
    · intro seq
      cases seq with
      | @next _ _ _ next mid _ _ _ one rest =>
        exact ⟨.yield next,mid,visit_iff.mpr ⟨_,one,rfl⟩,(ih ..).mpr rest⟩

def initial (p : Project) : Cache := ⟨{},p.images⟩

/-- The successful IO refresh is exactly a traversal of the manifest.
    Each actual check, error mapping, skipped update and propagated
    refusal is determined by its immediately preceding cache. -/
theorem refresh_iff : Returned (Project.refresh p texts changed) u out v ↔
    ∃ state, Sequence texts changed p.packages.toList (initial p) u state v ∧ out = {p with images := state.2} := by
  rw [visits,then_,←Array.forIn_toList]
  constructor
  · rintro ⟨state,t,seq,final_⟩
    obtain ⟨rfl,rfl⟩ := given.mp final_
    exact ⟨state,(sequence_iff _).mp seq,rfl⟩
  · rintro ⟨state,seq,rfl⟩
    exact ⟨state,v,(sequence_iff _).mpr seq,rfl⟩

def Preserves (inv : Table → Prop) (texts : Overlay) (xs : List PackageInput) :=
  ∀ spec ∈ xs, ∀ images u value v, inv images → Review texts spec images u value v → inv (images.insert spec.request.identity value)

theorem Sequence.preserves (run : Sequence texts changed xs start u state v) (seed : inv start.2)
    (put : Preserves inv texts xs) : inv state.2 := by
  induction run with
  | done => exact seed
  | next one rest ih =>
    apply ih _ (fun spec h => put _ (List.mem_cons_of_mem _ h))
    cases one with
    | retained _ => exact seed
    | inspected _ read => exact put _ List.mem_cons_self _ _ _ _ seed read

theorem maintains (run : Returned (Project.refresh p texts changed) u out v) (seed : inv p.images)
    (put : Preserves inv texts p.packages.toList) : out.packages = p.packages ∧ inv out.images := by
  obtain ⟨state,seq,rfl⟩ := refresh_iff.mp run
  exact ⟨rfl,seq.preserves seed put⟩

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
