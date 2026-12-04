-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Frozen
import ViveProofs.Renderer.Views.Relocate.Backing

/-! The directional guard ensures each future load is outside all
    earlier destinations. Every prefix therefore agrees with a
    single memmove from the initial byte array. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

variable {j : Job} {k i : Nat} {m : Heap}

theorem steady : j.direct = true ↔ j.steady ∧ 0 < j.laps.toNat ∧ Room j := by
  have room : Room j ↔ j.fits j.src ∧ j.fits j.dst :=
    ⟨fun x => ⟨x.src,x.dst⟩,fun x => ⟨x.1,x.2⟩⟩
  rw [room]
  cases dir : j.down
  · by_cases fit : j.src ≤ j.view.len
    · have enough := UInt64.le_iff_toNat_le.mp fit
      simp [Job.direct,Job.steady,Job.fits,dir,UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _ fit,←UInt64.toNat_inj]
      omega
    · simp [Job.direct,Job.steady,Job.fits,dir,fit]
      have bad : ¬j.src.toNat ≤ j.view.len.toNat := fun h => fit (UInt64.le_iff_toNat_le.mpr h)
      omega
  · simp [Job.direct,Job.steady,Job.fits,dir,UInt64.le_iff_toNat_le,←UInt64.toNat_inj]
    omega

private theorem independent (room : Room j) (order : j.steady) (prev : k < i) (next : i < j.laps.toNat) :
    (j.address j.src i).toNat ≠ (j.address j.dst k).toNat := by
  rw [address room.src next,address room.dst (Nat.lt_trans prev next)]
  have a := room.src
  have b := room.dst
  unfold Job.fits at a b
  unfold Job.steady at order
  cases dir : j.down <;> simp [dir] at * <;> omega

private theorem kept {d : Descriptor} (diff : a.toNat ≠ b.toNat) (write : d.store? m b x = some out) :
    d.load? out a = d.load? m a := by
  rw [load_store write,if_neg]
  cases h : d.data
  · simp [Descriptor.store?,Descriptor.at?,h] at write
  · simp [Descriptor.at?,h,Location.plus,diff]

theorem intact (ready : j.direct) (trace : j.history m k = some o) (future : k ≤ i) (fit : i < j.laps.toNat) :
    j.view.load? o.heap (j.address j.src i) = j.view.load? m (j.address j.src i) := by
  obtain ⟨order,_,room⟩ := steady.mp ready
  induction k generalizing o with
  | zero => cases Option.some.inj trace; rfl
  | succ k ih =>
    obtain ⟨before,was,body⟩ := Option.bind_eq_some.mp trace
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp body
    obtain ⟨_,write,e⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj e
    exact (kept (independent room order (by omega) fit) write).trans (ih was (by omega))

theorem frozen (ready : j.direct) (fit : k ≤ j.laps.toNat) : j.snapshot m k = j.history m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Job.snapshot,Job.history,ih (by omega)]
    cases path : j.history m k
    · rfl
    · simp only [bind,Option.bind]
      rw [intact ready path (Nat.le_refl k) (by omega)]

theorem lastIndex (pos_ : 0 < j.laps.toNat) (ok : Room j) : j.last = j.address j.src (j.laps.toNat-1) := by
  have n : j.laps.toNat-1+1 = j.laps.toNat := by omega
  unfold Job.last Job.address Job.pos
  split
  · rw [n]
    simp
  · have le : 1 ≤ j.laps.toNat := by omega
    rw [show (j.laps.toNat-1).toUInt64 = j.laps-1 by simpa using UInt64.ofNat_sub le]
    simp only [UInt64.sub_eq_add_mul,UInt64.add_assoc]

theorem lastSample (perm : j.direct) (done : j.history m j.laps.toNat = some o) :
    ∃ x, j.view.load? m j.last = some x ∧ o.last = some x := by
  obtain ⟨_,nz,room⟩ := steady.mp perm
  rw [←frozen perm (Nat.le_refl _),show j.laps.toNat = (j.laps.toNat-1)+1 by omega] at done
  obtain ⟨_,_,body⟩ := Option.bind_eq_some.mp done
  obtain ⟨x,read,tail⟩ := Option.bind_eq_some.mp body
  obtain ⟨_,_,e⟩ := Option.bind_eq_some.mp tail
  cases Option.some.inj e
  exact ⟨x,by rw [lastIndex nz room]; exact read,rfl⟩

end ViveProofs.Renderer.Views.Relocate
