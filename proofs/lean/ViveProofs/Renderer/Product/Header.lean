-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Arithmetic
import ViveProofs.Renderer.Words.Algebra

/-! Both definitions selected from the actual helper header produce
the fields used by the scalar word-product expression. -/
namespace ViveProofs.Renderer.Product
open Vive.C.Scalar Header Renderer.Workers
open Header.Product (inputs declare load native portable)
open Arithmetic (word Val initVar initWord publish)
variable {s : Bindings} {key name : String} {get : Lookup} {wide : Bool} {text : String}

abbrev expected (a b : UInt64) := (small (upper a b),small (a*b))

private theorem native_apply (a b : UInt64) : native.apply a b = some (expected a b) := by
  let first := inputs a b
  let next := ("full",big (amount a b)) :: first
  have left : WordVal (environment first) (load "a") a := rfl
  have right : WordVal (environment first) (load "b") b := rfl
  have product := (eval_binary .mul (eval_cast_eq left (input a)) right).trans (times a b)
  have made : declare (inputs a b) ("full",.uwide,.binary .mul (.cast .uwide (load "a")) (load "b")) = some next :=
    initVar product (fits (bound a b))
  have value : Eval (environment next) (load "full") .uwide (amount a b) := rfl
  have result := publish (high value) (low value) (UInt64.toNat_lt _) (UInt64.toNat_lt _)
  simpa only [Header.Product.Function.apply,native,List.foldlM_cons,List.foldlM_nil,made,bind,Option.bind,pure] using result

private theorem transferCarry (ll : Val s (load "ll") (Limbs.ll a b)) (hl : Val s (load "hl") (Limbs.hl a b))
    (lh : Val s (load "lh") (Limbs.lh a b)) : Val s Header.Product.carry (Limbs.carry a b) := by
  have size := Limbs.carry_lt a b
  have first := Arithmetic.right ll
  have next := Arithmetic.take hl
  have last := Arithmetic.take lh
  have room : Limbs.rest (Limbs.ll a b) + Limbs.digit (Limbs.hl a b) < 2^64 := by unfold Limbs.carry at size; omega
  exact Arithmetic.plus rfl size (Arithmetic.plus rfl room first next) last

private theorem firstDigit (read : Val s (load name) n) :
    declare s (key,.u64,Header.Product.lo name) = some ((key,word (Limbs.digit n)) :: s) :=
  initWord (Arithmetic.take read) (Nat.lt_trans (Limbs.digit_lt _) (by decide))

private theorem lastDigit (read : Val s (load name) n) (h : n < 2^64) :
    declare s (key,.u64,Header.Product.hi name) = some ((key,word (Limbs.rest n)) :: s) :=
  initWord (Arithmetic.right read) (Nat.lt_trans (Limbs.rest_lt h) (by decide))

private theorem multiplied (va : a < 2^32) (vb : b < 2^32)
    (left : Val s (load x) a) (right : Val s (load y) b) :
    declare s (key,.u64,Header.Product.mul x y) = some ((key,word (a*b)) :: s) :=
  initWord (Arithmetic.times left right va vb) (Limbs.mul_lt va vb)

private theorem finishHigh (ah : Val s (load "ah") (Limbs.rest a)) (bh : Val s (load "bh") (Limbs.rest b))
    (hl : Val s (load "hl") (Limbs.hl a b)) (lh : Val s (load "lh") (Limbs.lh a b))
    (extra : Val s (load "carry") (Limbs.carry a b)) (aa : a < 2^64) (bb : b < 2^64)
    (size : Limbs.high a b < 2^64) : Val s Header.Product.high (Limbs.high a b) := by
  have seed : Val s (Header.Product.mul "ah" "bh") (Limbs.hh a b) :=
    Arithmetic.times ah bh (Limbs.rest_lt aa) (Limbs.rest_lt bb)
  have first := Arithmetic.right hl
  have second := Arithmetic.right lh
  have third := Arithmetic.right extra
  unfold Limbs.high at size
  have one : Limbs.hh a b + Limbs.rest (Limbs.hl a b) < 2^64 := by omega
  have two : Limbs.hh a b + Limbs.rest (Limbs.hl a b) + Limbs.rest (Limbs.lh a b) < 2^64 := by omega
  exact Arithmetic.plus rfl size (Arithmetic.plus rfl two (Arithmetic.plus rfl one seed first) second) third

private theorem portable_apply (x y : UInt64) : portable.apply x y = some (expected x y) := by
  let a := x.toNat
  let b := y.toNat
  have aa : a < 2^64 := UInt64.toNat_lt x
  have bb : b < 2^64 := UInt64.toNat_lt y
  have al := Limbs.digit_lt a
  have bl := Limbs.digit_lt b
  have ah := Limbs.rest_lt aa
  have bh := Limbs.rest_lt bb
  let v₀ := inputs x y
  let v₁ := ("al",word (Limbs.digit a)) :: v₀
  let v₂ := ("bl",word (Limbs.digit b)) :: v₁
  let v₃ := ("ah",word (Limbs.rest a)) :: v₂
  let v₄ := ("bh",word (Limbs.rest b)) :: v₃
  let v₅ := ("ll",word (Limbs.ll a b)) :: v₄
  let v₆ := ("hl",word (Limbs.hl a b)) :: v₅
  let v₇ := ("lh",word (Limbs.lh a b)) :: v₆
  let v₈ := ("carry",word (Limbs.carry a b)) :: v₇
  have h₁ : declare (inputs x y) ("al",.u64,Header.Product.lo "a") = some v₁ := firstDigit (n := a) rfl
  have h₂ : declare v₁ ("bl",.u64,Header.Product.lo "b") = some v₂ := firstDigit (n := b) rfl
  have h₃ : declare v₂ ("ah",.u64,Header.Product.hi "a") = some v₃ := lastDigit rfl aa
  have h₄ : declare v₃ ("bh",.u64,Header.Product.hi "b") = some v₄ := lastDigit rfl bb
  have h₅ : declare v₄ ("ll",.u64,Header.Product.mul "al" "bl") = some v₅ := multiplied al bl rfl rfl
  have h₆ : declare v₅ ("hl",.u64,Header.Product.mul "ah" "bl") = some v₆ := multiplied ah bl rfl rfl
  have h₇ : declare v₆ ("lh",.u64,Header.Product.mul "al" "bh") = some v₇ := multiplied al bh rfl rfl
  have h₈ : declare v₇ ("carry",.u64,Header.Product.carry) = some v₈ :=
    initWord (transferCarry (s := v₇) (a := a) (b := b) rfl rfl rfl) (Limbs.carry_lt a b)
  have high := Limbs.high_exact x y
  have size : Limbs.high a b < 2^64 := by rw [high]; exact UInt64.toNat_lt _
  have top := finishHigh (s := v₈) (a := a) (b := b) rfl rfl rfl rfl rfl aa bb size
  have bottom : Val v₈ (Header.Product.mul "a" "b") (x*y).toNat :=
    Words.binary_u64 .mul (a := x) (b := y) (x := load "a") (y := load "b") rfl rfl
  have output := publish top bottom size (UInt64.toNat_lt (x*y))
  rw [high] at output
  simpa only [Header.Product.Function.apply,portable,List.foldlM_cons,List.foldlM_nil,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,bind,Option.bind,pure] using output

/-- Read and execute the selected function including the declarations
and both fields of the returned struct. -/
theorem verified (proof : Header.Product.Accepted wide text) (a b : UInt64) :
    (Header.Product.read wide text).bind (·.apply a b) = some (expected a b) := by
  rw [proof.parsed]
  change proof.fn.apply a b = _
  rcases proof.valid with h|h
  · rw [h,native_apply]
  · rw [h,portable_apply]

theorem linked (proof : Header.Product.Accepted wide text) (hx : WordVal get x a) (hy : WordVal get y b) :
    ∃ h l, (Header.Product.read wide text).bind (·.apply a b) = some (h,l) ∧
      (WordProduct.high (WordProduct.full x y)).eval get = some h ∧
      (WordProduct.low (WordProduct.full x y)).eval get = some l :=
  ⟨_,_,verified proof a b,high (full hx hy),low (full hx hy)⟩

end ViveProofs.Renderer.Product
