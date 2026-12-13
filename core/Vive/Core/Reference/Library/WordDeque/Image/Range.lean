-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Image.Update
import Vive.Core.IndexedBuffer.Move

/-! Lift the exact overlap-safe range transfer to a sparse image.
    Its precondition mentions only the source, destination and
    freshly covered slots. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Image
open IndexedBuffer
variable {s : Image α}
def transfer (s : Image α) (a b n : Nat) := {s with cell := Move.effect s.cell a b n}
structure Movable (s : Image α) (a b n : Nat) : Prop where
  src : a+n ≤ s.cap
  dst : b+n ≤ s.cap
  live : ∀ i, Move.inside a n i → (s.cell i).isSome
  fresh : Move.vacant s.cell a b n

theorem fetch (s : Image α) (lt : i < s.cap) : Move.read s.cells i = (s.cell i).map Resident.value := by
  unfold Move.read; rw [getElem!_pos s.cells i (by simpa),atIndex s i lt]

theorem Movable.transfer (h : Movable s a b n) :
    moveWithin s.cells a (a+n) b = some (s.transfer a b n).cells := by
  obtain ⟨src,dst,live,space⟩ := h
  have pv : ∀ i, Move.inside a n i → (Move.read s.cells i).isSome := by
    intro i h
    rw [fetch s (Nat.lt_of_lt_of_le h.2 src)]
    simpa using live i h
  have vacancy : Move.vacant (Move.read s.cells) a b n := by
    intro i h out
    rw [fetch s (Nat.lt_of_lt_of_le h.2 dst),space i h out]; rfl
  obtain ⟨ys,eq,sz,act⟩ := Move.exact_move s.cells (by simpa) (by simpa) pv vacancy
  rw [eq]
  apply congrArg some
  apply Array.ext
  · rw [sz,size,size]; rfl
  · intro i left right
    have lt : i < s.cap := by rw [sz,size] at left; exact left
    have hit := congrFun act i
    rw [show Move.read ys i = ys[i] from getElem!_pos ys i left] at hit
    rw [hit,atIndex (s.transfer a b n) i lt]
    change Move.effect (Move.read s.cells) a b n i = (Move.effect s.cell a b n i).map Resident.value
    unfold Move.effect
    split
    · rename_i hit
      apply fetch; unfold Move.inside at hit; omega
    · split
      · rfl
      · exact fetch s lt

theorem Holds.transfer (src : Holds f i s) (a : Address f first lo) (b : Address f dest dst)
    (n : Address f stop (lo+len)) (ok : s.Movable lo dst len) :
    runOp policy f m (.smoveWithin i first stop dest) =
      .ok ⟨true,f.set! i (some (s.transfer lo dst len).storage),m⟩ := by
  obtain ⟨a,raw,aa⟩ := a
  obtain ⟨b,target,bb⟩ := b
  obtain ⟨n,size_,nn⟩ := n
  simp only [runOp,src.indexed,raw,target,size_,aa,bb,nn,ok.transfer,bind,Except.bind,pure,Except.pure]
  rfl
end Image

end Vive.Core.Reference.Library.WordDeque
