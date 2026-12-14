-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition Destruction

/-- A request may consume an attempt but can charge capacity only on success. -/
theorem requested (allowed : Reference.request policy m n = (ok,after)) :
    after.owners = m.owners ∧ after.held = m.held + (if ok then n else 0) ∧
    after.released = m.released ∧ after.hostReleased = m.hostReleased := by
  unfold Reference.request at allowed
  split at allowed
  · rename_i zero
    cases allowed
    simp [beq_iff_eq.mp zero]
  · cases allowed
    simp; split <;> simp_all

theorem refused (allowed : Reference.request policy m n = (false,after)) :
    Step s m ⟨false,s,after⟩ := by
  obtain ⟨owners,held,ids,handles⟩ := requested allowed
  exact ⟨by simp [owners],fun a => by cases a <;> simp [Asset.held,Asset.released,owners,held,ids,handles]⟩

theorem funded (allowed : Reference.request policy m n = (true,after))
    (grown : ∀ a : Asset, a.frame next = a.frame s + a.quota n) : Step s m ⟨true,next,after⟩ := by
  obtain ⟨owners,held,ids,handles⟩ := requested allowed
  refine ⟨by simp [owners],fun a => ?_⟩
  cases a <;> simp [grown,Asset.held,Asset.released,Asset.quota,owners,held,ids,handles]; omega

theorem charge (ready : Room s d)
    (allowed : Reference.request policy m n = (true,after)) (account : ∀ a : Asset, a.value v = a.quota n) :
    Step s m ⟨true,s.set! d (some v),after⟩ := by
  apply funded allowed
  intro a
  simpa [ready.2 a,account] using a.set s ready.1 (some v)

theorem new_owner {resources : Resources} (seen : Matches rs args row s)
    (width : ∀ vs, initial () = .ok vs → vs.size = n)
    (raw : newOwner policy s m d n initial = .ok out) :
    Handled rs args s m out ⟨row.set! d (.data .owner),some row⟩ (Room s d) := by
  unfold newOwner at raw
  cases eq : Reference.request policy m n with
  | mk ok mem =>
    cases ok <;> simp only [eq,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at raw
    · cases raw; exact ⟨⟨_,rfl,seen⟩,fun _ => refused eq⟩
    obtain ⟨cells,values,more⟩ := Result.bind_ok raw
    cases more
    refine ⟨seen.put d (Fact.stored .owner),fun ready => ?_⟩
    obtain ⟨owners,held,ids,handles⟩ := requested eq
    refine ⟨by simp [owners],fun a => ?_⟩
    have made := a.set s ready.1 (some (.owner mem.owners cells))
    simp only [ready.2 a,Nat.add_zero,Asset.some,Asset.owned,width cells values] at made
    simp only [made]
    cases a <;> simp [Asset.held,Asset.released,Asset.quota,owners,held,ids,handles]
    all_goals (repeat' split) <;> omega

theorem drop_value (funds : Asset.capacity.frame s ≤ m.held) (item : s[i]! = some v) :
    Step s m ⟨true,s.set! i none,release v m⟩ := by
  obtain ⟨inv,account⟩ := inventory_exists v
  have limit := Asset.capacity.bounded (inFrame item)
  rw [item,Asset.some,Asset.account _ account] at limit
  have enough : inv.capacity ≤ m.held := Nat.le_trans limit funds
  rw [release_inventory account]
  refine ⟨Nat.le_refl _,fun a => ?_⟩
  have remove := a.set s (inFrame item) none
  have receipts := a.dispose enough
  rw [item,Asset.some,Asset.account _ account,Asset.none] at remove
  change a.frame s + a.released m + a.held (inv.apply m) =
    a.frame (s.set! i none) + a.released (inv.apply m) + a.held m
  omega

theorem release_space (funds : Asset.capacity.frame s ≤ m.held) (item : s[i]! = some v)
    (onlySpace : ∀ a : Asset, a.value v = a.quota n) :
    Step s m ⟨true,s.set! i none,{m with held := m.held-n}⟩ := by
  have limit := Asset.capacity.bounded (inFrame item)
  rw [item,Asset.some,onlySpace] at limit
  have enough : n ≤ m.held := Nat.le_trans limit funds
  refine ⟨Nat.le_refl _,fun a => ?_⟩
  have remove := a.set s (inFrame item) none
  rw [item,Asset.some,onlySpace,Asset.none] at remove
  cases a <;> simp [Asset.held,Asset.released,Asset.quota] at remove ⊢ <;> omega

end Vive.Core.Reference.Ownership
