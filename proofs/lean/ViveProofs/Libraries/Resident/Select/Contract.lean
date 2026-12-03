-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.Capture

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Select

open FrameOccupancy.Composition

def fields (cap : Nat) (xs : Storage) (first count rank : UInt64) : Slots :=
  #[some (.buffer cap xs),word first,word count,word rank]

private theorem arguments (w : Window) (xs : Storage) (rank : UInt64) :
    publicArgs w xs rank.toNat = fields w.cap xs w.first w.count rank := by
  unfold publicArgs Window.args reg Window.n fields
  rw [show w.count.toNat.toUInt64 = w.count from UInt64.ofNat_toNat,show rank.toNat.toUInt64 = rank from UInt64.ofNat_toNat]
  rfl

structure Positioned (ord : Order Value) (xs ys : Storage) (first count rank : Nat) (ok : Bool) : Prop where
  returned : ok = true ↔ rank < count
  size : ys.size = xs.size
  moves : Edits first (first+count) (contents xs) (contents ys)
  untouched : count ≤ rank → ys = xs
  ranked : ok = true → AtRank ord (shift (contents ys) first) 0 rank count

/-- The publicly visible root buffer, window and rank of the captured
    natural worker. Only the declared key projection is inspected.
    Every swap moves the entire resident, including any owned payload. -/
theorem NaturalWorker.correct [Resources] (g : NaturalWorker rs p q) (cap : Nat) (xs : Storage)
    (first count rank : UInt64) (inside : first.toNat + count.toNat ≤ xs.size)
    (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (typed : ∀ i, i < count.toNat → Shaped rs (layout rs g.ty) (contents xs (i+first.toNat)))
    (sizes : ∀ i, i < count.toNat → g.implementation.plan.Sized (contents xs (i+first.toNat))) :
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (fields cap xs first count rank)) m ok (fields cap ys first count rank) m ∧
      Positioned g.implementation.plan.order xs ys first.toNat count.toNat rank.toNat ok := by
  let d := g.implementation
  obtain ⟨cost,ok,ys,ran,pass,post_⟩ := d.run cap first count rank inside addressable
    (fun i h => d.declared.ready (typed i h) (sizes i h))
  simp only [arguments] at ran
  exact ⟨cost,ok,ys,ran,pass,post_.valid.size,post_.whole,post_.outside,post_.selection.ranked⟩

end Select

end ViveProofs.Libraries.Resident
