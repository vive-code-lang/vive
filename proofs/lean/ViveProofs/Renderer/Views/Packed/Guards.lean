-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Operands
import ViveProofs.Renderer.Views.Packed.Memory

/-! Evaluate refusal predicates after staging the offset and value in the C block. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive Reference Native
open C.Scalar (Expr Lookup)
open C.Views.Packed (locals)
open ViewC.Packed (short room large either branch)
open Workers (WordVal)
variable {get : Lookup} {len x y : UInt64} {l : ByteLayout}

theorem staged (arg : ViewC.reads vars source expr) (word : WordVal get expr x) :
    WordVal (locals get i v) expr x := by
  unfold ViewC.reads at arg
  split at arg <;> first | exact word | contradiction

private theorem above (x_ : WordVal get a x) (y_ : WordVal get b y) : Test get (.binary .gt a b) (y < x) := by
  unfold Test
  rw [eval_binary .gt x_ y_]
  change some (C.Scalar.truth (C.Scalar.CType.u64.convert y.toNat < C.Scalar.CType.u64.convert x.toNat)) = _
  simp only [Workers.word_cast,Int.ofNat_lt,UInt64.lt_iff_toNat_lt]

private theorem orTest (lhs : Test get a u) (rhs : Test get b v) : Test get (.orElse a b) (u || v) := by
  unfold Test at *
  rw [Expr.eval,lhs,rhs]
  cases u <;> cases v <;> rfl

private theorem constant (n : UInt64) : WordVal get (.literal .u64 n.toNat) n := eval_literal (word_range n)

private theorem count (l : ByteLayout) : l.bytes.toUInt64.toNat = l.bytes := by cases l <;> decide

private theorem small (l : ByteLayout) : ByteAccess.Parsing.Word get (.literal .int l.bytes) l.bytes.toUInt64 := by
  refine ⟨.int,?_,?_⟩ <;> cases l <;> first | rfl | decide

private theorem subtracted (h : WordVal get a len) :
    WordVal get (.binary .sub a (.literal .int l.bytes)) (len-l.bytes.toUInt64) := by
  have n : Eval get (.literal .int l.bytes) .int l.bytes.toUInt64.toNat := by cases l <;> rfl
  exact (eval_binary .sub h n).trans (Words.sub len l.bytes.toUInt64)

private theorem distance (len x width : UInt64) :
    (decide (len < width) || decide (len-width < x)) = decide (len.toNat < x.toNat + width.toNat) := by
  by_cases h : width ≤ len
  · simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ h]
    have := UInt64.le_iff_toNat_le.mp h
    simp only [show ¬len.toNat < width.toNat by omega,decide_false,Bool.false_or,decide_eq_decide]
    omega
  · have lt : len < width := by simpa using h
    have := UInt64.lt_iff_toNat_lt.mp lt
    simp [lt,show len.toNat < x.toNat + width.toNat by omega]

theorem indexed (size_ : WordVal get (.load (.outer (.field ptr "len"))) len) :
    Test (locals get x val) (short ptr (.reg k) l) (len.toNat < x.toNat + l.bytes) := by
  have n : WordVal (locals get x val) (.load (.outer (.field ptr "len"))) len := size_
  have offset : WordVal (locals get x val) (.load (.temp 0)) x := by rfl
  have check := orTest ((asWord n).lt (small l)) (above offset (subtracted (l := l) n))
  simpa only [short,distance,count] using check

private theorem bounded (read : readArg s idx = .ok x)
    (size_ : WordVal get (.load (.outer (.field ptr "len"))) len) :
    Test (locals get x val) (short ptr idx l) (len.toNat < x.toNat + l.bytes) := by
  have n : WordVal (locals get x val) (.load (.outer (.field ptr "len"))) len := size_
  cases idx with
  | reg _ => exact indexed size_
  | lit pos =>
    cases read
    have fits := l.literalEnd?_fits x len
    cases end_ : l.literalEnd? x with
    | none =>
      simp [end_] at fits
      simp only [short,end_,fits,decide_true]
      rfl
    | some stop =>
      simp [end_,UInt64.le_iff_toNat_le] at fits
      have same : len < stop ↔ len.toNat < x.toNat + l.bytes := by rw [UInt64.lt_iff_toNat_lt]; omega
      simpa only [short,end_,same] using (asWord n).lt (asWord (constant stop))

private def Rejection (get : Lookup) (bad : Prop) [Decidable bad] : Option Expr → Prop
  | none => ¬bad
  | some e => Test get e (decide bad)

variable {a b : Prop} [Decidable a] [Decidable b]

private theorem joined (lhs : Rejection get a e) (rhs : Rejection get b f) : Rejection get (a ∨ b) (either e f) := by
  cases e <;> cases f <;> simp only [either,Rejection] at *
  · exact fun alt => alt.elim lhs rhs
  · simpa [lhs] using rhs
  · simpa [rhs] using lhs
  · simpa using orTest lhs rhs

private theorem selected (hit : Rejection get a opt) :
    C.Views.Packed.failure (branch opt no) get = some (if a then some (C.label no) else none) := by
  cases opt with
  | none => simp [branch,C.Views.Packed.failure,show ¬a from hit]
  | some e =>
    have test_ : Test get e (decide a) := hit
    simp [branch,C.Views.Packed.failure,condition test_]

private theorem sizeRange (h : l.bytes = 8) (val : UInt64) : val ≤ l.maxValue := by
  simp only [ByteLayout.maxValue,h,Nat.sub_self,Nat.zero_mul,UInt64.le_iff_toNat_le]
  have := val.toNat_lt
  change val.toNat ≤ 18446744073709551615
  omega

private theorem sized {check : Bool} (omitted : check = false → y ≤ l.maxValue) :
    Rejection (locals get x (some y)) (l.maxValue < y) (large check l) := by
  have v : WordVal (locals get x (some y)) (.load (.temp 1)) y := rfl
  unfold large
  split
  · exact above v (constant l.maxValue)
  · rename_i h
    have fits : y ≤ l.maxValue := by
      cases check
      · exact omitted rfl
      · apply sizeRange
        simpa using h
    simpa [Rejection] using fits

variable {check : Bool} (read : readArg s idx = .ok x)
variable (size_ : WordVal get (.load (.outer (.field ptr "len"))) len)
variable (omitted : check = false → x.toNat + l.bytes ≤ len.toNat)
include read size_ omitted

private theorem contained : Rejection (locals get x val) (len.toNat < x.toNat + l.bytes) (room check ptr idx l) := by
  cases check
  · simpa [room,Rejection] using omitted rfl
  · exact bounded read size_

theorem readTest : C.Views.Packed.failure (branch (room check ptr idx l) no) (locals get x none) =
    some (if len.toNat < x.toNat + l.bytes then some (C.label no) else none) :=
  selected (contained read size_ omitted)

theorem writeTest {size : Bool} (fits : size = false → y ≤ l.maxValue) :
    C.Views.Packed.failure (branch (either (room check ptr idx l) (large size l)) no) (locals get x (some y)) =
      some (if len.toNat < x.toNat + l.bytes ∨ l.maxValue < y then some (C.label no) else none) :=
  selected (joined (contained read size_ omitted) (sized fits))

end ViveProofs.Renderer.Views.Packed
