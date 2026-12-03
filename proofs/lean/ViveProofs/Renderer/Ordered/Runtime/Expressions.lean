-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime
import ViveProofs.Renderer.Ordered.Evaluation
import ViveProofs.Renderer.Views.Runtime.Expressions

/-! Value, branch and pointer-write laws for the parsed helper bodies. -/
namespace ViveProofs.Renderer.Ordered.Runtime
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Workers (WordVal word_cast)
open Renderer.Views.Runtime (WordAt TestAt)
variable {ctx : Bindings} {get : Lookup} {e x y : Expr} {a b : UInt64}

theorem read {p : Place} (hit : ctx.lookup p = some (number a)) :
    WordInput (lookup ctx) (.load (.outer p)) a := by
  constructor <;> simp [WordVal,Eval,Expr.type,Expr.eval,lookup,hit,number]

theorem flag {p : Place} (hit : ctx.lookup p = some (truth bit)) :
    Expr.eval (lookup ctx) (.load (.outer p)) = some (truth bit) := by
  simp [Expr.eval,lookup,hit]

theorem ret (arg : TestAt .specified ctx e bit) :
    Body.result name ctx (.ret e) = some ⟨bit,resultWord ctx name⟩ := by
  rw [Body.result,arg.ret]
  rfl

theorem branch (arg : TestAt .specified ctx e bit) :
    Body.result name ctx (.branch e yes no) = if bit then Body.result name ctx yes else Body.result name ctx no := by
  rw [Body.result,arg.branch]
  cases bit <;> rfl

theorem bind (arg : WordVal (lookup ctx) e a) :
    Body.result name ctx (.bind p .word e more) = Body.result name ((p,number a)::ctx) more := by
  have w : WordAt .specified ctx e a := arg
  rw [Body.result,w.bind]
  rfl

theorem resultWord_bind (ctx : Bindings) (key : String) (a : UInt64) :
    resultWord ((output key,number a)::ctx) key = some a := by
  simp [resultWord,number]

theorem failed (ctx : Bindings) :
    Body.result name ctx Expected.failed = some ⟨false,resultWord ctx name⟩ := rfl

theorem success (ctx : Bindings) :
    Body.result name ctx (.ret Expected.one) = some ⟨true,resultWord ctx name⟩ := rfl

theorem cond_false (zero : e.eval get = some (truth false)) (yes : x.type get = some .u64)
    (no : WordInput get y b) : WordInput get (.cond e x y) b := by
  obtain ⟨ty,v⟩ := no
  constructor
  · rw [Expr.type,yes,ty]; rfl
  · unfold WordVal Eval at *
    rw [Expr.eval,yes,ty,zero,v]
    simp [truth,show CType.u64.common .u64 = .u64 from rfl,converted,word_cast]

theorem space (zero : e.eval get = some (truth false)) (base : WordInput get x a) :
    WordInput get (Expected.space e x) (Forward.maximum-a) :=
  cond_false zero base.1 ((WordInput.literal Forward.maximum).minus base)

theorem room (down : Expected.down.eval get = some (truth false)) (base : WordInput get x a)
    (stride : WordInput get Expected.step b) (nz : b ≠ 0) :
    WordInput get (Expected.room x) (Forward.capacity a b) :=
  (space down base).div stride nz

theorem more (left : WordInput (lookup ctx) x a) (right : WordInput (lookup ctx) y b) :
    TestAt .specified ctx (.binary .gt x y) (decide (b < a)) := by
  apply TestAt.flag
  rw [eval_binary .gt left.2 right.2, Words.gt]
  simp [UInt64.lt_iff_toNat_lt]

theorem inc_left (v : WordInput get x a) :
    WordVal get (.binary .add Expected.one x) (a+1) := by
  unfold WordVal Eval
  rw [Expr.eval,v.2,UInt64.add_comm a 1]
  exact Words.add 1 a

theorem add_false (v : WordInput get x a) (zero : y.eval get = some (truth false)) :
    WordVal get (.binary .add x y) a := by
  have same := Words.add a 0
  rw [UInt64.add_zero] at same
  unfold WordVal Eval
  rw [Expr.eval,v.2,zero]
  exact same

theorem and_false (zero : e.eval get = some (truth false)) :
    (Expr.andAlso e x).eval get = some (truth false) := by rw [Expr.eval,zero]; rfl

theorem offset (lo stride : UInt64) (i : Bool) :
    Body.result "value" (displacement lo (.forward i stride)) Expected.offset = some ⟨true,some lo⟩ := by
  let env := displacement lo (.forward i stride)
  let get := lookup env
  let neg := Expected.variable_ "negative"
  let x := Expected.variable_ "base"
  let y := Expected.variable_ "offset"
  have e : neg.eval get = some (truth false) := flag rfl
  have left : WordInput get x lo := read rfl
  have right : WordInput get y 0 := read rfl
  have fits := more right (space e left)
  have never : decide (Forward.maximum - lo < 0) = false := by simp [UInt64.lt_iff_toNat_lt]
  rw [never] at fits
  have val : WordInput get (.binary .add x y) lo := by
    constructor
    · rw [Expr.type,left.1,right.1]; rfl
    · have sum := (eval_binary .add left.2 right.2).trans (Words.add lo 0)
      rw [UInt64.add_zero] at sum
      exact sum
  have moved := cond_false e (left.minus right).1 val
  unfold Expected.offset
  rw [branch fits,if_neg Bool.false_ne_true,bind moved.2,success,resultWord_bind]

end ViveProofs.Renderer.Ordered.Runtime
