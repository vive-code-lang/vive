-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Order

/-! A write deposits digits from least to most significant at
    the format’s physical positions. The prefix receives exactly
    the encoding, preserving all other bytes and memory effects. -/
namespace Vive.Core.Reference.Library.Endian

open Interleaving (valid)
variable {m : Memory} {v : ByteView} {s : Format} {n x : Nat}

def put (s : Format) (v : ByteView) (x n : Nat) (m : Memory) : Nat → Memory
  | 0 => m
  | i+1 => Bytes.write (put s v x n m i) v (index s n i) (digit x i)

def contents (s : Format) (v : ByteView) (x n : Nat) (m : Memory) (i) :=
  if i<n then encode s x n i else Bytes.byte m v i
private def progress (s : Format) (v : ByteView) (x n : Nat) (m : Memory) (k i : Nat) :=
  if i<n ∧ index s n i<k then encode s x n i else Bytes.byte m v i

private theorem next (lt : k<n) :
    (if i = index s n k then digit x k else progress s v x n m k i) = progress s v x n m (k+1) i := by
  by_cases here : i = index s n k
  · subst i; simp [progress,encode,inside s lt,inverse s lt]
  rw [if_neg here]
  by_cases fit : i<n
  · have ne : index s n i ≠ k := mt (equal_index s fit lt).mp here
    have e : index s n i < k ↔ index s n i < k+1 := by omega
    simp only [progress,e]
  · simp [progress,fit]

private theorem writing (ok : valid m v) (ext : v.external) (fit : n ≤ v.length) (k : Nat) (le : k ≤ n) :
    Bytes.Edited v m (put s v x n m k) (progress s v x n m k) := by
  induction k with
  | zero => exact (Bytes.Edited.same ..).agrees (by simp [progress])
  | succ k ih =>
    have lt : k<n := by omega
    have t := (ih (by omega)).write ok (Nat.lt_of_lt_of_le (inside s lt) fit) (digit x k) ext
    exact t.agrees (fun _ _ => next lt)

def written (s : Format) (v : ByteView) (x n : Nat) (m : Memory) := put s v x n m n
theorem edited (ok : valid m v) (ext : v.external) (fit : n ≤ v.length) :
    Bytes.Edited v m (written s v x n m) (contents s v x n m) := by
  apply (writing ok ext fit n (Nat.le_refl _)).agrees
  intro i _
  by_cases small : i<n
  · simp [progress,contents,small,inside s small]
  · simp [progress,contents,small]

theorem read_after_write (ok : valid m v) (ext : v.external) (fit : n ≤ v.length) (small : x < radix n) :
    decode s (Bytes.byte (written s v x n m) v) n = x := by
  have hit := edited (x := x) (s := s) ok ext fit
  refine (congr_decode _ ?_).trans (decode_encode _ small)
  intro i lt
  rw [hit.atIndex i (Nat.lt_of_lt_of_le lt fit)]; simp [contents,lt]

theorem write_after_read (ok : valid m v) (ext : v.external) (fit : n ≤ v.length) :
    written s v (decode s (Bytes.byte m v) n) n m = m := by
  apply Bytes.Edited.unchanged (v := v)
  apply (edited ok ext fit).agrees
  intro i _; unfold contents; split
  · exact encode_decode _ _ (by assumption)
  · rfl

end Vive.Core.Reference.Library.Endian
