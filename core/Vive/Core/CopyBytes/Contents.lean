-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Writes

/-! The observable contents of a region after an interval of byte writes. -/
namespace Vive.Core.CopyBytes

theorem data_read (data : ByteArray) (i : Nat) : data[i]! = data.data[i]! := by
  by_cases ok : i < data.size
  · rw [getElem!_pos data i ok, getElem!_pos data.data i ok]; rfl
  · rw [getElem!_neg data i ok, getElem!_neg data.data i ok]

theorem write_size (b : ByteArray) (start n : Nat) (f : Nat → UInt8) :
    (writeBytes b start f n).size = b.size := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [writeBytes,ByteArray.size,ByteArray.set!] using ih

theorem write_at (b : ByteArray) (start : Nat) (f : Nat → UInt8) (n i : Nat) :
    (writeBytes b start f n).data[i]? =
      b.data[i]?.map (fun old => if start ≤ i ∧ i < start+n then f (i-start) else old) := by
  induction n with
  | zero => simp [writeBytes,show ¬(start ≤ i ∧ i < start) by omega]
  | succ n ih =>
    rw [writeBytes]
    change ((writeBytes b start f n).data.set! (start+n) (f n))[i]? = _
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
    by_cases last : start+n = i
    · subst i
      have size : (writeBytes b start f n).data.size = b.data.size := write_size b start n f
      rw [if_pos rfl,size]
      by_cases fit : start+n < b.data.size <;> simp [fit,Nat.add_sub_cancel_left,getElem?_neg]
    · have same : (start ≤ i ∧ i < start+(n+1)) = (start ≤ i ∧ i < start+n) := propext (by omega)
      simp only [if_neg last,ih,same]

theorem write_outside? (b : ByteArray) (n : Nat) (away : i < start ∨ start+n ≤ i) :
    (writeBytes b start f n).data[i]? = b.data[i]? := by
  rw [write_at]
  simp [show ¬(start ≤ i ∧ i < start+n) by omega]

theorem write_outside (b : ByteArray) (n : Nat) (away : i < start ∨ start+n ≤ i) :
    (writeBytes b start f n)[i]! = b[i]! := by
  simp only [data_read,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,write_outside? b n away]

theorem write_lane (b : ByteArray) (fit : start+n ≤ b.size) (inside : i < n) :
    (writeBytes b start f n)[start+i]! = f i := by
  have valid : start+i < b.data.size := show start+i < b.size by omega
  rw [data_read,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,write_at,getElem?_pos b.data _ valid]
  simp [inside,Nat.add_sub_cancel_left]

theorem write_same (b : ByteArray) (same : ∀ i < n, b.data[start+i]? = some (f i)) :
    writeBytes b start f n = b := by
  suffices eq : (writeBytes b start f n).data = b.data by
    cases h : writeBytes b start f n; cases b; simp_all
  apply Array.ext_getElem?
  intro i
  by_cases hit : start ≤ i ∧ i < start+n
  · have old := same (i-start) (by omega)
    rw [show start+(i-start) = i by omega] at old
    simp [write_at,hit,old]
  · exact write_outside? _ _ (by omega)

end Vive.Core.CopyBytes
