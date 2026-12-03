-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.JoinProof

/-! Compare source merges with an arbitrary declarative context,
    even when the context lists its parent sets in another order.
    Only the slot properties determining weakening must agree. -/
namespace Vive.Core.Check.Join

open Typing

structure Aligned (g : Env) (slots : Array Slot) : Prop where
  width : g.slots.size = slots.size
  cell : ∀ i < slots.size, Weakens (g.slot i) = Weakens slots[i]!

theorem Aligned.refl (g : Env) : Aligned g g.slots :=
  ⟨rfl,fun i hi => by simp [Env.slot,getElem!_pos g.slots i hi,hi]⟩

theorem held (s : Live) (i : Nat) : s[i]?.getD .vacant = s[i]! := by
  rw [getElem!_def]
  cases s[i]? <;> rfl

theorem Aligned.fits (slotsOk : Aligned g slots) : Fits g a b ↔
    a.size = slots.size ∧ b.size = slots.size ∧ ∀ i < slots.size, Weakens slots[i]! a[i]! b[i]! := by
  simp only [Fits,slotsOk.width,List.mem_range,held]
  constructor
  · exact fun ⟨wa,wb,each⟩ => ⟨wa,wb,fun i hi => by rw [← slotsOk.cell i hi]; exact each i hi⟩
  exact fun ⟨wa,wb,each⟩ => ⟨wa,wb,fun i hi => by rw [slotsOk.cell i hi]; exact each i hi⟩

private theorem best {t : SlotState} (left : Weakens slot a u) (right : Weakens slot b u)
    (valid : States.Bounded n u) (hit : mergeSlot slot n a b = some t) :
    Weakens slot a t ∧ Weakens slot b t ∧ Weakens slot t u := by
  obtain ⟨_,eq,l,r,low⟩ := mergeSlot_least (States.to_normal left valid) (States.to_normal right valid)
  cases Option.some.inj (eq.symm.trans hit)
  exact ⟨States.weakens l,States.weakens r,States.compose (States.weakens low) (States.from_normal valid)⟩

/-- An actual merge bounded by a declarative input subsumes both
    arrivals and is at least as precise as their common bound. -/
theorem fits_merge {upper : Live} (slotsOk : Aligned g slots)
    (bound : ∀ s ∈ upper.toList, States.Bounded g.slots.size s)
    (first : Fits g a upper) (second : Fits g b upper) (hit : joinLive slots a b = .ok merged) :
    Fits g a (merged.getD a) ∧ Fits g b (merged.getD a) ∧ Fits g (merged.getD a) upper := by
  obtain ⟨wa,width,l⟩ := slotsOk.fits.mp first
  obtain ⟨wb,_,r⟩ := slotsOk.fits.mp second
  obtain ⟨size,_,each⟩ := joinLive_selected wa hit
  have out := size.trans wa
  have cell (i : Nat) (hi : i < slots.size) := best (l i hi) (r i hi) (t := (merged.getD a)[i]!) (n := slots.size)
    (by
      have here : i < upper.size := by rwa [width]
      rw [← slotsOk.width]
      apply bound
      simp [getElem!_pos upper i here])
    (by rw [← choose_eq,each i hi]; rfl)
  exact ⟨slotsOk.fits.mpr ⟨wa,out,fun i h => (cell i h).1⟩,
    slotsOk.fits.mpr ⟨wb,out,fun i h => (cell i h).2.1⟩,
    slotsOk.fits.mpr ⟨out,width,fun i h => (cell i h).2.2⟩⟩

end Vive.Core.Check.Join
