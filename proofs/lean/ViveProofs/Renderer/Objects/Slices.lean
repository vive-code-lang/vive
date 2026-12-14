-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Arrays.Helper
import ViveProofs.Renderer.Views.Group.Checks

namespace ViveProofs.Renderer.Objects
namespace Arrays
open Vive
open C.Objects.Arrays
open C.Objects.Arrays.Helper (Body expected var env)
open C.Scalar (Expr Lookup)
open Workers (WordVal)
variable {get_ : Lookup}

private theorem comparison (a : WordVal get_ x i) (b : WordVal get_ y j) :
    Renderer.Test get_ (.binary .gt x y) (i > j) := by
  have cmp := (eval_binary .gt a b).trans (Words.gt i j)
  simpa [Renderer.Test,UInt64.lt_iff_toNat_lt] using cmp

private theorem either (a : Renderer.Test get_ x i) (b : Renderer.Test get_ y j) :
    Renderer.Test get_ (.orElse x y) (i || j) := by
  unfold Renderer.Test at *
  rw [Expr.eval,a,b]
  cases i <;> cases j <;> rfl

private theorem applyExpected (size i n : UInt64) (w : Nat) (child : UInt64 → UInt64 → C.Objects.Machine.Datum) :
    expected.apply size i n w child = some (if i > size || n > size-i then none
      else if n.toNat = 0 then some .emptySlice else some (child (i*w.toUInt64) n)) := by
  let get_ := env size i n w.toUInt64
  have len : WordVal get_ (var "len") size := rfl
  have first : WordVal get_ (var "start") i := rfl
  have count : WordVal get_ (var "count") n := rfl
  have stride : WordVal get_ (var "stride") w.toUInt64 := rfl
  have rem_ : WordVal get_ (.binary .sub (var "len") (var "start")) (size-i) :=
    (eval_binary .sub len first).trans (Words.sub size i)
  have gate : C.Views.test get_ expected.refused = some (i > size || n > size-i) :=
    Views.condition (either (comparison first len) (comparison count rem_))
  have mul : WordVal get_ expected.offset (i*w.toUInt64) :=
    (eval_binary .mul first stride).trans (Words.mul i w.toUInt64)
  have delta := Views.integer mul
  have set_ : C.Views.value get_ expected.count = some n := Views.integer count
  have used : C.Views.test get_ expected.nonempty = some (n.toNat != 0) := by
    change C.Views.test get_ (var "count") = _
    rw [C.Views.test,count]
    by_cases z : n.toNat = 0
    · simp [z,Words.number]
    have y : (n.toNat : Int) ≠ 0 := by omega
    simp only [Words.number,Option.map_some',bne_iff_ne.mpr z,bne_iff_ne.mpr y]
  unfold get_ at gate delta set_ used
  by_cases z : n = 0
  · have nz : n.toNat = 0 := by simp [z]
    simp only [Body.apply,gate,used,delta,set_,nz,bind,Option.bind,pure]
    split <;> simp [z,guard]
  · have nz : n.toNat ≠ 0 := fun eq => z (UInt64.toNat_inj.mp eq)
    simp only [Body.apply,gate,used,delta,set_,bind,Option.bind,pure]
    split <;> simp [nz]

theorem opens (p : C.Objects.Machine.Loan) (i n : UInt64) (w : Nat) : expected.run p i n w = some (issued p i n w) := by
  unfold Body.run
  rw [applyExpected]
  rfl

theorem declaration (active : Helper.checked text) : Helper.declared text :=
  ((C.Slice.layout? text).get (Bool.and_eq_true_iff.mp active).1).down

/-- Linking a parsed runtime helper supplies the same machine
    operation in every object worker, including recursive calls. -/
theorem linked (active : Helper.checked text) :
    Helper.invoke text = fun src i n stride => some (issued src i n stride) := by
  have header : Helper.parse text = some expected := eq_of_beq (Bool.and_eq_true_iff.mp active).2
  funext src i n stride
  simp [Helper.invoke,header,opens]

/-- The same parsed helper selects an interval of a borrowed allocation. -/
theorem linkedDescriptor (active : Helper.checked text) (v : C.Objects.View) (b i n : UInt64) (w : Nat) :
    Helper.invokeDescriptor text v i n w = some ((v.opening b i n w 1 .same).map windowValue) := by
  have header : Helper.parse text = some expected := eq_of_beq (Bool.and_eq_true_iff.mp active).2
  simp only [Helper.invokeDescriptor,header,Option.bind,C.Objects.View.opening]
  rw [applyExpected]
  by_cases z : n = 0
  · simp [z,windowValue]; split <;> simp [windowValue]
  · have nz : n.toNat ≠ 0 := fun eq => z (UInt64.toNat_inj.mp eq)
    simp [nz,z,C.Objects.View.position]; split <;> simp [z,windowValue]

end Arrays

end ViveProofs.Renderer.Objects
