-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Capture

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

open FrameOccupancy.Composition

def fields (cap : Nat) (xs : Storage) (first count : UInt64) : Slots :=
  #[some (.buffer cap xs),word first,word count]

private theorem arguments (w : Window) (xs : Storage) :
    w.args xs = fields w.cap xs w.first w.count := by
  unfold Window.args reg Window.n fields
  rw [show w.count.toNat.toUInt64 = w.count from UInt64.ofNat_toNat]

/-- The input shape and representable lengths are needed only for the
    current slice. The returned order uses exactly the declared key. -/
theorem NaturalWorker.correct [Resources] (g : NaturalWorker rs p q) (cap : Nat) (xs : Storage)
    (first count : UInt64) (inside : first.toNat + count.toNat ≤ xs.size)
    (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (typed : ∀ i, i < count.toNat → Shaped rs (layout rs g.ty) (contents xs (i+first.toNat)))
    (sizes : ∀ i, i < count.toNat → g.implementation.plan.Sized (contents xs (i+first.toNat))) :
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (fields cap xs first count)) m true (fields cap ys first count) m ∧
      ys.size = xs.size ∧ Edits first.toNat (first.toNat+count.toNat) (contents xs) (contents ys) ∧
      Sorted g.implementation.plan.order (shift (contents ys) first.toNat) count.toNat := by
  let d := g.implementation
  obtain ⟨cost,ys,ran,valid,_,spec⟩ := d.run cap first count inside addressable
    (fun i h => d.declared.ready (typed i h) (sizes i h))
  simp only [arguments] at ran
  exact ⟨cost,ys,ran,valid.size,Window.whole valid spec.edits.moves,(spec.sorted rfl).all⟩

end Unstable

end ViveProofs.Libraries.Resident
