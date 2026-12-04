-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Spelling
import Vive.Core.Reference.Library.Endian.Word

/-! Continuation bytes supply six low bits to the decoded value.
    Each concatenation has a natural-number interpretation because
    its low digit fits and its high part is bounded. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

namespace Payload
def digit (x : UInt8) (n : Nat) := x.toUInt64 &&& (2^n-1 : Nat).toUInt64
def tail (x : UInt8) := digit x 6
def first (x : UInt8) := if x.toNat<128 then x.toUInt64 else
  if x.toNat<224 then digit x 5 else if x.toNat<240 then digit x 4 else digit x 3
theorem mod_ (x : UInt8) (h : 2^n-1<2^64) : (digit x n).toNat=x.toNat%2^n := by
  rw [digit,UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' h,UInt8.toNat_toUInt64,Nat.and_two_pow_sub_one_eq_mod]
theorem value {x : UInt8} (h : continuation x.toNat) : (tail x).toNat=x.toNat-128 := by
  rw [tail,mod_ _ (by decide)]
  unfold continuation at h; omega
theorem bounded (x) : (tail x).toNat<64 := by rw [tail,mod_ _ (by decide)]; omega
theorem header (x : UInt8) (h : lead x.toNat) :
    (first x).toNat =
      if x.toNat<128 then x.toNat else if x.toNat<224 then x.toNat-192
        else if x.toNat<240 then x.toNat-224 else x.toNat-240 := by
  unfold first
  split
  · simp
  unfold lead at h
  split
  · rw [mod_ _ (by decide)]; omega
  split <;> rw [mod_ _ (by decide)] <;> omega
theorem top (x : UInt8) : (first x).toNat<256 := by
  unfold first
  split
  · rw [UInt8.toNat_toUInt64]; exact x.toNat_lt
  split
  · rw [mod_ _ (by decide)]; omega
  split <;> rw [mod_ _ (by decide)] <;> omega

def join (bits : Nat) (x y : UInt64) := (x <<< bits.toUInt64) ||| y
theorem assemble (x y : UInt64) (h : bits<64) (low : y.toNat<2^bits) (fit : 2^bits*x.toNat+y.toNat<2^64) :
    (join bits x y).toNat=2^bits*x.toNat+y.toNat := by
  rw [join,Endian.join _ _ h low fit,UInt64.toNat_ofNat_of_lt' fit]
def append (x : UInt64) (y : UInt8) := join 6 x (tail y)
theorem appends (x : UInt64) (y : UInt8) (h : x.toNat<2^32) :
    (append x y).toNat=64*x.toNat+(tail y).toNat :=
  assemble _ _ (by decide) (bounded y) (by have := bounded y; omega)
def forward (f : Octets) (k : Nat) :=
  (List.range k).foldl (fun v i => append v (f (i+1))) (first (f 0))
@[simp] theorem empty (f) : forward f 0=first (f 0) := rfl
theorem joined (f : Octets) (k) : forward f (k+1)=append (forward f k) (f (k+1)) := by
  simp [forward,List.range_succ]
theorem room (f : Octets) (le : k≤2) : (forward f k).toNat<2^32 := by
  have a := top (f 0)
  have b := bounded (f 1)
  have c := bounded (f 2)
  have x := appends (first (f 0)) (f 1) (by omega)
  have y := appends (append (first (f 0)) (f 1)) (f 2) (by omega)
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · rw [empty]; omega
  · rw [joined,empty]; simp only [Nat.reduceAdd]; omega
  · rw [joined,joined,empty]; simp only [Nat.reduceAdd]; omega
theorem added (f : Octets) (h : k≤2) (h' : continuation (f (k+1)).toNat) :
    (forward f (k+1)).toNat=64*(forward f k).toNat+((f (k+1)).toNat-128) := by
  rw [joined,appends _ _ (room f h),value h']
theorem decoded {f : Octets} (v : Scalar f n) : (forward f (size f-1)).toNat=codePoint f := by
  have start := header (f 0) v.begins
  have each (k : Nat) (h : k+1<size f) : (forward f (k+1)).toNat=64*(forward f k).toNat+((f (k+1)).toNat-128) :=
    added f (by have := length f; omega) (valid_cont (v.bytes _ (by omega) h))
  unfold size width head codePoint number
  by_cases a : (f 0).toNat<128
  · simp [a,head,first]
  have b₁ := each 0 (by simp [size,width,head,a]; split <;> first | omega | split <;> omega)
  simp only [Nat.reduceAdd,empty] at b₁
  by_cases b : (f 0).toNat<224
  · simp [a,b,head] at start ⊢; omega
  have b₂ := each 1 (by simp [size,width,head,a,b]; split <;> omega)
  simp only [Nat.reduceAdd] at b₂
  by_cases c : (f 0).toNat<240
  · simp [a,b,c,head] at start ⊢; omega
  have b₃ := each 2 (by simp [size,width,head,a,b,c])
  simp only [Nat.reduceAdd] at b₃
  simp [a,b,c,head] at start ⊢; omega
end Payload

end Vive.Core.Reference.Library.UTF8.Characters
