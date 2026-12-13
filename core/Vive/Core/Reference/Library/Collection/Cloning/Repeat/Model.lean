-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Model
import Vive.Core.Reference.Library.BufferRepeat.Growth

/-! The slice repetition model concatenates whole copies of
    the original window. The high product word decides overflow
    before the model issues an allocation request. -/
namespace Vive.Core.Reference.Library.Collection

/-- Both repetition and separator sizing check the high product word. -/
theorem productFits (n : Nat) (w : UInt64) (fit : n < 2^64) :
    (IR.Bin.mulHi.eval n.toUInt64 w == 0) = decide (n*w.toNat < 2^64) := by
  have lt := Nat.mul_lt_mul_of_lt_of_lt fit w.toNat_lt
  have hi : (IR.Bin.mulHi.eval n.toUInt64 w).toNat = n*w.toNat/2^64 := by
    rw [IR.Bin.eval,UInt64.toNat_ofNat_of_lt' fit]
    exact UInt64.toNat_ofNat_of_lt' ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_zero,hi]
  omega

namespace Cloning.Repeat
structure Request extends Boundary.Slice where
  copies : UInt64
namespace Request
variable (s : Request)
abbrev width := s.data.size
abbrev times := s.copies.toNat
def total := s.width*s.times
def high := IR.Bin.mulHi.eval s.width.toUInt64 s.copies
def fits_ := s.total<2^64
instance : Decidable s.fits_ := inferInstanceAs (Decidable (_<_))
theorem high_zero : (s.high == 0) = decide s.fits_ := productFits s.width s.copies s.fits
theorem multiply : IR.Bin.mul.eval s.width.toUInt64 s.copies=s.total.toUInt64 := by simp [IR.Bin.eval,total,times]
def row := List.ofFn (fun i : Fin s.width => s.data[i.val])
@[simp] theorem width_ : s.row.length=s.width := List.length_ofFn
def rows (n : Nat) := (List.replicate n s.row).flatten
theorem rows_next (n) : s.rows (n+1)=s.rows n++s.row := by
  unfold rows; rw [List.replicate_succ',List.flatten_append]; simp
@[simp] theorem rows_length (n) : (s.rows n).length=s.width*n := by
  induction n with
  | zero => simp [rows]
  | succ n ih => rw [rows_next,List.length_append,ih,width_,Nat.mul_succ]
theorem rows_add (a b : Nat) : s.rows (a+b) = s.rows a ++ s.rows b := by
  unfold rows
  rw [←List.replicate_append_replicate,List.flatten_append]

theorem material : IndexedBuffer.materialize s.data = s.row.toArray := by
  apply Array.ext
  · simp [IndexedBuffer.materialize,Subarray.size,width,Nat.min_eq_left s.data.stop_le_array_size]
  · intro i h k
    simp [IndexedBuffer.materialize,row]
    rfl

theorem prefix_ (le : b ≤ a) : (s.rows a).toArray.extract 0 (s.width*b) = (s.rows b).toArray := by
  rw [show a = b+(a-b) by omega]
  rw [rows_add,←List.append_toArray,show s.width*b=(s.rows b).toArray.size by simp,
      Array.extract_append_left,Array.extract_size]

theorem extent : s.width * BufferRepeat.copied n k = BufferRepeat.copied (s.width*n) (s.width*k) := by
  unfold BufferRepeat.copied
  rw [←Nat.mul_sub_left_distrib,Nat.mul_min_mul_left]

theorem again (le : k ≤ s.times) :
    IndexedBuffer.extendWithin (s.rows k).toArray s.total 0 (BufferRepeat.copied s.total (s.width*k)) =
      some (s.rows (BufferRepeat.grown s.times k)).toArray := by
  rw [total, ←extent]
  let t := BufferRepeat.copied s.times k
  have less : t ≤ k := Nat.min_le_right _ _
  have room : k+t ≤ s.times := by unfold t BufferRepeat.copied; omega
  have valid : 0 ≤ s.width*t ∧ s.width*t ≤ (s.rows k).toArray.size ∧
      (s.rows k).toArray.size +(s.width*t-0) ≤ s.width*s.times := by
    simp only [List.size_toArray,rows_length,Nat.sub_zero,←Nat.mul_add]
    exact ⟨Nat.zero_le _,Nat.mul_le_mul_left _ less,Nat.mul_le_mul_left _ room⟩
  rw [IndexedBuffer.extendWithin,if_pos valid,prefix_ _ less,BufferRepeat.grown,rows_add,List.append_toArray]

def result := if s.fits_ then Reference.request s.policy s.mem s.total else (false,s.mem)
def ok := s.result.1
def after := s.result.2
def prefixValue (k : Nat) := Value.buffer s.total (s.rows k).toArray
def vector := s.prefixValue s.times
theorem once (h : s.copies = 1) : s.vector = .buffer s.width s.row.toArray := by
  simp [vector,prefixValue,rows,total,times,h]
theorem empty (e : s.total=0) : s.vector=.buffer s.total #[] := by
  have empty : s.rows s.times=[] := List.length_eq_zero_iff.mp ((s.rows_length _).trans e)
  rw [vector,prefixValue,empty]
def arg := some (Store.slice s.data)
def out := if s.ok then some s.vector else none
def args (dst : Option Value) := #[s.arg,word s.copies,dst]
def work := if s.total = 0 then 0 else if s.width = 1 then s.times else BufferRepeat.rounds s.times 1
theorem rounds_bound (wider : s.width ≠ 1) : s.work ≤ 64 := by
  unfold work
  rw [if_neg wider]
  split
  · exact Nat.zero_le _
  · exact BufferRepeat.rounds_bound s.copies
def spec : Adapter.Call := ⟨s.args none,s.mem,s.policy,s.work,s.ok,s.args s.out,s.after⟩
end Request
end Cloning.Repeat

end Vive.Core.Reference.Library.Collection
