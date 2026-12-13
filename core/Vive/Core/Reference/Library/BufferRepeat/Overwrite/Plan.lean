-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Body

/-! A short fill is direct. A longer fill writes a nonempty seed
    pattern and then copies positive blocks from that pattern. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
def unit (x : UInt64) := if 1 < x then x else 1
theorem unit_nat (x : UInt64) : (unit x).toNat = max 1 x.toNat := by
  unfold unit
  split <;> simp_all [UInt64.lt_iff_toNat_lt] <;> omega
theorem unit_ne (x : UInt64) : unit x ≠ 0 := by
  intro hz
  have n := unit_nat x
  rw [hz] at n
  simp at n; omega

structure Plan where
  size : UInt64
  direct : Bool
  initial : Nat

namespace Plan
def layout (r : Request w) (stride : UInt64) : Plan :=
  let size := unit stride
  let direct := decide (size = 1 ∨ r.count ≤ 2048 / size)
  ⟨size,direct,if direct then r.width else (unit (256 / size)).toNat⟩
def flag (plan : Plan) : UInt64 := if plan.direct then 1 else 0
theorem zero_flag (a : Plan) : (a.flag == 0) = !a.direct := by
  cases tag : a.direct <;> simp [flag,tag]

def span (plan : Plan) := (unit (16384 / plan.size)).toNat
theorem bounds (r : Request w) (stride : UInt64) :
    let a := layout r stride
    a.initial ≤ r.width ∧ (if a.direct then a.initial = r.width else 0 < a.initial) := by
  simp only [layout]
  split
  · simp
  · rename_i h
    have pos : 0 < (unit stride).toNat := by rw [unit_nat]; omega
    have short : 256 / (unit stride).toNat ≤ 2048 / (unit stride).toNat :=
      (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
    simp only [decide_eq_true_eq,not_or,UInt64.le_iff_toNat_le,UInt64.toNat_div] at h
    rw [unit_nat,UInt64.toNat_div]
    change max 1 (256 / (unit stride).toNat) ≤ r.count.toNat ∧ 0 < max 1 (256 / (unit stride).toNat)
    change _ ∧ ¬r.count.toNat ≤ 2048 / (unit stride).toNat at h
    have := Nat.zero_le (2048 / (unit stride).toNat); omega
theorem positive (plan : Plan) : 0 < plan.span := by
  unfold span; rw [unit_nat]; omega
end Plan

namespace Request
variable (r : Request w)
def dest (k : Nat) := (r.start + k).toUInt64
theorem fits (ok : r.ok) (h : k ≤ r.width) : r.start+k < 2^64 := by
  have stop := (of_decide_eq_true ok).2
  have := r.fit
  unfold Request.stop at stop
  omega
theorem offset (ok : r.ok) (h : k ≤ r.width) : (r.dest k).toNat = r.start + k :=
  UInt64.toNat_ofNat_of_lt' (r.fits ok h)
theorem test (ok : r.ok) (hi : i ≤ r.width) (hj : j ≤ r.width) :
    IR.Cmp.lt.eval (r.dest i) (r.dest j) = decide (i < j) := by
  simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,r.offset ok hi,r.offset ok hj]
def work (a : Plan) (v : Vars) (k : Nat) : Vars :=
  {v with
    past := word r.stop.toUInt64,sum := word r.stop.toUInt64,
    size := word a.size,flag := word a.flag,cursor := word (r.dest k)}
def slots (a : Plan) (v : Vars) (k : Nat) (xs : Array Value) := (r.work a v k).slots r xs
def header (a : Plan) (v : Vars) (k : Nat) :=
  r.slots a {v with span := word a.span.toUInt64} k (r.pattern k)
theorem publicSlots (v : Vars) : Prefix (r.args xs) (v.slots r xs) := rfl
end Request

theorem minimum (left : readArg s i = .ok x.toUInt64) (right : readArg s j = .ok y.toUInt64)
    (a : x < UInt64.size) (b : y < UInt64.size) :
    runOp policy s m (.select .lt dst i j i j) = .ok ⟨true,s.set! dst (word (min x y).toUInt64),m⟩ := by
  by_cases less : x < y
  · simp [runOp,left,right,cmp_lt a b,less,Nat.min_eq_left (Nat.le_of_lt less),bind,Except.bind,pure,Except.pure]
  · simp [runOp,left,right,cmp_lt a b,less,Nat.min_eq_right (Nat.le_of_not_gt less),bind,Except.bind,pure,Except.pure]

theorem positive (rd : readArg s i = .ok x) :
    runOp policy s m (.select .lt dst (.lit 1) i i (.lit 1)) = .ok ⟨true,s.set! dst (word (unit x)),m⟩ := by
  have one : readArg s (.lit 1) = .ok 1 := rfl
  by_cases lt : 1 < x <;> simp [runOp,rd,one,unit,IR.Cmp.eval,lt,bind,Except.bind,pure,Except.pure]

theorem divide (rd : readArg s i = .ok x) (nz : x ≠ 0) :
    runOp policy s m (.divmod q rem (.lit n) i) =
      .ok ⟨true,(s.set! q (word (n / x))).set! rem (word (n % x)),m⟩ := by
  have top : readArg s (.lit n) = .ok n := rfl
  simp [runOp,rd,top,nz,bind,Except.bind,pure,Except.pure]

namespace Request
variable (r : Request w)
theorem dest_add (k n : Nat) : r.dest k + n.toUInt64 = r.dest (k+n) := by
  simp [dest,UInt64.ofNat_add,Nat.add_assoc,UInt64.add_assoc]
theorem dest_start (k : Nat) : r.first + k.toUInt64 = r.dest k := by simp [dest,start]
theorem filled (k : Nat) : r.dest k - r.first = k.toUInt64 := by rw [←dest_start,UInt64.add_comm,UInt64.add_sub_cancel]
theorem todo (h : k ≤ r.width) : r.stop.toUInt64 - r.dest k = (r.width-k).toUInt64 := by
  rw [stop,dest,word_sub (show r.start+k ≤ r.start+r.width by omega)]
  congr 1; omega
end Request

def chunk (a : Plan) (k width : Nat) := min a.span (min k (width-k))
theorem fits_chunk {k width : Nat} (a : Plan) (hk : 0 < k) (left : k < width) :
    let n := chunk a k width
    0 < n ∧ n ≤ k ∧ k+n ≤ width := by
  have := a.positive
  simp only [chunk]; omega
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
