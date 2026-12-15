-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Hole
import ViveProofs.Libraries.Resident.Swap
import ViveProofs.Libraries.StructuralKeys.Declared

namespace ViveProofs.Libraries.BinaryHeap

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

def object (cap : Nat) (xs : Storage) := Value.record [.buffer cap xs]

structure Ready (key : Plan) (xs : Storage) : Prop where
  width : xs.size<UInt64.size
  keys : ∀ i, i<xs.size → key.Ready (contents xs i)

structure Ordered (key : Plan) (xs : Storage) : Prop extends Ready key xs where
  tree : Heap key.order (contents xs) 0 xs.size

variable {k : Plan} {xs ys : Storage}

theorem at_ (lo : i<xs.size) : xs[i]?=some (contents xs i) := by simp [contents,lo]
theorem Ready.fit (s : Ready k xs) (lo : i<xs.size) : i<UInt64.size := Nat.lt_trans lo s.width

theorem Ready.swap (s : Ready k xs) (lo : i<xs.size) (hi : j<xs.size) : Ready k (xs.swap i j) := by
  refine ⟨by simpa using s.width,fun p live => ?_⟩
  rw [Resident.Window.contents_swap lo hi]
  exact s.keys _ (exchange_inside lo hi (by simpa using live))

theorem swap (site : q.code[pc]?=some (.step (.swap buf a b) y z))
    (width : xs.size<UInt64.size) (left : i<xs.size) (right : j<xs.size)
    (data : liveAt (packed n s) buf=.ok (.buffer cap xs))
    (one : readArg (packed n s) a=.ok i.toUInt64) (two : readArg (packed n s) b=.ok j.toUInt64)
    (next : At p pol q n y m (s.set buf (some (.buffer cap (xs.swap i j)))) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next
  rw [swap_buffer_at data one two,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans left width),UInt64.toNat_ofNat_of_lt' (Nat.lt_trans right width)]
  simp [IndexedBuffer.swap,left,right,packed_set,-Array.set!_eq_setIfInBounds]

/-- Exchanges affect only the active prefix, even if an
    incremental append has already added later elements. -/
structure Repaired (key : Plan) (n : Nat) (xs ys : Storage) : Prop where
  size : ys.size=xs.size
  ready : Ready key ys
  moves : Moves n (contents xs) (contents ys)
  tree : Heap key.order (contents ys) 0 n

theorem Repaired.done (s : Ready k xs) (ok : Heap k.order (contents xs) 0 n) : Repaired k n xs xs :=
  ⟨rfl,s,.same,ok⟩

theorem Repaired.step (left : i<n) (right : j<n) (limit : n≤xs.size)
    (s : Repaired k n (xs.swap i j) ys) : Repaired k n xs ys := by
  have moved := s.moves
  rw [Resident.Window.contents_swap (by omega) (by omega)] at moved
  exact ⟨by simpa using s.size,s.ready,.next left right moved,s.tree⟩

theorem Repaired.ordered (s : Repaired k xs.size xs ys) : Ordered k ys :=
  ⟨s.ready,by rw [s.size];exact s.tree⟩

end ViveProofs.Libraries.BinaryHeap
