-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Bytes

/-! For a fresh word buffer, the ordered memcpy calls put all
eight bytes of every initialized word at its original offset.
The per-byte theorem also applies to the actual byte encodings. -/
namespace ViveProofs.Renderer.Copying

open Vive.C.Copying

private theorem whole (n i : Nat) (lt : i < n) :
    (List.range 8).all (fun j =>
      copied (n*8) (n*8) 0 (fun x => if n*8 ≤ x then some (x-n*8) else none) (i*8+j) == some (i*8+j)) := by
  apply List.all_eq_true.mpr
  intro j mem
  have small := List.mem_range.mp mem
  have hit : Inside (n*8) 0 (i*8+j) := by unfold Inside; omega
  simp [copied,hit]
  omega

theorem words (xs : Array UInt64) (fit : xs.size*8 ≤ maxSize) :
    expected.words maxSize xs = xs.map some := by
  have sep : Disjoint (xs.size*8) (xs.size*8) 0 := by simp [Disjoint]
  unfold Library.words
  dsimp only
  rw [transfer fit sep]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_mapIdx,Array.getElem?_map]
  by_cases lt : i < xs.size
  · simp only [whole _ _ lt,↓reduceIte]
  · rw [getElem?_neg xs i lt]
    rfl

theorem linked_words (parsed : Checked header) (xs : Array UInt64) (fit : xs.size*8 ≤ maxSize) :
    (read header).map (·.words maxSize xs) = some (xs.map some) := by
  rw [parsed]
  exact congrArg some (words xs fit)

end ViveProofs.Renderer.Copying
