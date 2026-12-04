-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Builder
import Vive.Core.Reference.Library.Body

/-! The word repetition model concatenates whole copies of
    the original window. The high product word decides overflow
    before the model issues an allocation request. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning

namespace Repeat
structure Source extends Boundary.Slice where
  words : ∀ i (h : i<data.size), ∃ w,data[i]=Value.word w
structure Request extends Source where copies : UInt64
namespace Request
variable (s : Request)
abbrev width := s.data.size
abbrev times := s.copies.toNat
def total := s.width*s.times
def high := IR.Bin.mulHi.eval s.width.toUInt64 s.copies
def fits_ := s.total<2^64
instance : Decidable s.fits_ := inferInstanceAs (Decidable (_<_))
theorem high_zero : (s.high==0)=decide s.fits_ := by
  have lt : s.total<2^64*2^64 := Nat.mul_lt_mul_of_lt_of_lt s.fits s.copies.toNat_lt
  have b : s.total/2^64<2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  have n : s.high.toNat=s.total/2^64 := by
    unfold high; rw [IR.Bin.eval,UInt64.toNat_ofNat_of_lt' s.fits]; exact UInt64.toNat_ofNat_of_lt' b
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_zero,n,fits_]
  omega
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
def cells (n i : Nat) := (s.rows n ++ s.row.take i).toArray
theorem next (h : i<s.width) : s.cells n (i+1)=(s.cells n i).push s.data[i] := by
  have eq : s.row[i]'(by simpa using h)=s.data[i] := by simp [row]
  simp only [cells,List.take_succ_eq_append_getElem (by simpa using h : i<s.row.length),eq,←List.append_assoc]
  simp [Array.append_push]
theorem nextRow (n) : s.cells n s.width=s.cells (n+1) 0 := by
  unfold cells
  rw [←width_,List.take_length,rows_next];simp
theorem room (j : n<s.times) (k : i<s.width) : (s.cells n i).size<s.total := by
  have := Nat.mul_le_mul_left s.width (show n+1≤s.times from j)
  simp [cells,total,Nat.mul_succ] at *; omega
def result := if s.fits_ then Reference.request s.policy s.mem s.total else (false,s.mem)
def ok := s.result.1
def after := s.result.2
def seed (n i) := Value.buffer s.total (s.cells n i)
def vector := Value.buffer s.total (s.rows s.times).toArray
theorem finish : s.seed s.times 0=s.vector := by simp [seed,cells,vector]
theorem empty (e : s.total=0) : s.vector=.buffer s.total #[] := by
  have empty : s.rows s.times=[] := List.length_eq_zero_iff.mp ((s.rows_length _).trans e)
  rw [vector,empty]
def arg := some (Store.slice s.data)
def out := if s.ok then some s.vector else none
def args (dst : Option Value) := #[s.arg,word s.copies,dst]
def spec : Adapter.Call := ⟨s.args none,s.mem,s.policy,s.total,s.ok,s.args s.out,s.after⟩
end Request
end Repeat
end Cloning

end Vive.Core.Reference.Library.Collection
