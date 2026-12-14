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

theorem charge {resources : Resources} (seen : Matches rs args row s) (ready : disposable rs row[d]!)
    (allowed : Reference.request policy m n = (true,after)) (account : ∀ a : Asset, a.value v = a.quota n) :
    Step s m ⟨true,s.set! d (some v),after⟩ := by
  apply funded allowed
  intro a
  simpa [omitted a (seen.slot d) ready,account] using a.set s (within seen ready) (some v)

theorem new_owner (seen : Matches rs args row s) (ready : disposable rs row[d]!)
    (width : ∀ vs, initial () = .ok vs → vs.size = n)
    (raw : newOwner policy s m d n initial = .ok out) : Step s m out := by
  unfold newOwner at raw
  cases eq : Reference.request policy m n with
  | mk ok mem =>
    cases ok <;> simp only [eq,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at raw
    · cases raw; exact refused eq
    obtain ⟨cells,values,more⟩ := Result.bind_ok raw
    cases more
    obtain ⟨owners,held,ids,handles⟩ := requested eq
    refine ⟨by simp [owners],fun a => ?_⟩
    have made := a.set s (within seen ready) (some (.owner mem.owners cells))
    simp only [omitted a (seen.slot d) ready,Nat.add_zero,Asset.some,Asset.owned,width cells values] at made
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
