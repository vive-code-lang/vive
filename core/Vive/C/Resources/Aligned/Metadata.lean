-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Metadata
import Vive.C.Resources.Aligned.Results

/-! Recover the saved base from the eight actual metadata bytes under
either native byte order, even after intervening payload writes. -/
namespace Vive.C.Resources.Aligned

open Metadata (Order Bytes)

def Block.store (b : Block) (order : Order) (mem : Bytes) :=
  b.save.elim mem fun s => Metadata.write order mem s.at_.toNat s.value

def pointers (order : Order) (mem : Bytes) : Pointers := fun p => some (Metadata.read order mem p.toNat)

theorem Block.retained (b : Block) (order : Order) (mem : Bytes)
    {after_ : Bytes} (keep : ∀ s, b.save = some s → ∀ j < 8, after_ (s.at_.toNat+j) = b.store order mem (s.at_.toNat+j)) :
    b.Saved (pointers order after_) := by
  intro s h
  unfold pointers
  have same := Metadata.equal (s := order) (keep s h)
  rw [same]
  simp [Block.store,h,Metadata.saved]

theorem restored_bytes (rt : checked header) (ok : Alignment a)
    (allocated : allocate header maxAlign n a alloc = some out) (got : out.result = some b)
    {after_ : Bytes} (keep : ∀ s, b.save = some s → ∀ j < 8, after_ (s.at_.toNat+j) = b.store order mem (s.at_.toNat+j)) :
    deallocate header maxAlign n a (pointers order after_) b.data = some b.base := by
  obtain ⟨_,_,_,_,returned⟩ := original rt ok allocated got (b.retained order mem keep)
  exact returned

end Vive.C.Resources.Aligned
