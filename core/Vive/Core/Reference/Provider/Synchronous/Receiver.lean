-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Callback

/-! The selected receiver is removed exactly once from
    the suspended caller. The prepared descriptor can
    be a window, in which case its owning inventory
    and its parent’s inventory are both empty. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Ownership Replay
variable {f : Machine.Frame} (r : Request p f)

private theorem at_first (a : Asset) (hit : r.positions[0]? = some i) :
    a.slot f.slots[i]! = a.slot r.values[0]! := by
  obtain ⟨same,seen⟩ := prepare_projection r.prepared (List.mem_zipIdx_iff_getElem?.mpr hit)
  rw [CallInventory.value_eq_join r.values]
  rcases same with whole|⟨v,member⟩
  · rw [whole]; rfl
  have old := seen v member
  rw [←old]
  cases got : r.values[0]? with
  | none => simp
  | some arg =>
    cases arg with
    | none => simp
    | some x =>
      by_cases h : ∃ view, x = .byteView view
      · obtain ⟨_,rfl⟩ := h; simp
      have all_ : ∀ view, x ≠ .byteView view := fun v e => h ⟨v,e⟩
      obtain ⟨j,pos,eq⟩ := prepare_whole_source r.prepared all_ got
      rw [hit] at pos
      cases Option.some.inj pos
      rw [←old] at eq
      exact (all_ v (Option.some.inj eq.symm)).elim

private theorem removed (a : Asset) (s : Slots) (i : Nat) :
    a.frame (s.set! i none) + a.slot s[i]! = a.frame s := by
  by_cases bound : i < s.size
  · simpa using a.set s bound none
  rw [getElem!_neg s i bound]
  simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds,dif_neg bound]
  rfl

theorem charge (inside : 0 < r.values.size) (a : Asset) :
    assets (retained r) ks a + a.slot r.values[0]! = assets f ks a := by
  have pos : 0 < r.positions.length := by rwa [prepare_size r.prepared] at inside
  cases eq : r.positions with
  | nil => simp [eq] at pos
  | cons i tail =>
    have h := at_first r a (i := i) (by simp [eq])
    have loss := removed a f.slots i
    simp only [assets,retained,eq,←h]
    omega

theorem restore (inside : 0 < r.values.size)
    (handler : Balance (fun a => a.frame r.values) m (fun a => a.frame (r.values.set! 0 none)) n) :
    Balance (assets f ks) m (assets (retained r) ks) n := by
  refine ⟨handler.1,fun a => ?_⟩
  have transfer := handler.2 a
  dsimp only at transfer
  have local_ := charge (ks := ks) r inside a
  have consumed := removed a r.values 0
  omega

end Vive.Core.Reference.Provider.Synchronous
