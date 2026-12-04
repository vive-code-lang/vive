-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Span
import Vive.C.Scalar.Ordered.Span.Formula
import ViveProofs.Renderer.Ordered.Runtime.Shift

/-! Evaluate the short-circuit guards and the signed affine first
    address. A zero coefficient avoids the quotient altogether. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Span
open Vive.C.Views.Runtime (Bindings lookup number)
open Renderer.Views.Runtime (TestAt WordAt)
variable {ctx : Bindings} {x y : Expr} {a : Arguments}

theorem tested (h : TestAt .specified ctx x bit) : test ctx x = some bit := by
  obtain ⟨n,h,ok⟩ := h
  simp only [test,h,Option.map,ok]

theorem amount (h : WordInput (lookup ctx) x n) : value ctx x = some n := by
  rw [value,h.2]
  simp [Workers.word_cast]

private theorem skip (h : TestAt .specified ctx x false) : TestAt .specified ctx (.andAlso x y) false := by
  obtain ⟨v,ran,zero⟩ := h
  have same : v.val = 0 := by simpa using zero
  refine TestAt.flag ?_
  simp [Expr.eval,ran,same]

private theorem excessive {limit size scale_ base_} (bound : WordInput (lookup ctx) limit size)
    (base : WordInput (lookup ctx) Expected.base base_) (scale : WordInput (lookup ctx) Expected.scale scale_) :
    TestAt .specified ctx (Expected.excessive limit) (large base_ scale_ size) := by
  have positive := WordAt.flag scale.2
  by_cases nz : scale_ = 0
  · simp only [nz,bne_self_eq_false] at positive
    simpa [Expected.excessive,large,nz] using skip positive
  · exact positive.both (Runtime.more base (bound.div scale nz))

theorem first (a : Arguments) :
    Expected.function_.origin Vive.C.Scalar.Ordered.Runtime.Expected.offset a.inputs = some a.source := by
  let get := lookup a.inputs
  have sub : TestAt .specified a.inputs (Vive.C.Scalar.Ordered.Runtime.Expected.variable_ "subtract_base") a.subtractBase :=
    TestAt.flag (Runtime.flag rfl)
  have sign : TestAt .specified a.inputs Expected.sign a.subtractOffset := TestAt.flag (Runtime.flag rfl)
  have base : WordInput get Expected.base a.base := Runtime.read rfl
  have scale : WordInput get Expected.scale a.scale := Runtime.read rfl
  have offset : WordInput get Expected.offset a.offset := Runtime.read rfl
  have mul : WordInput get Expected.mul (a.base*a.scale) := base.product scale
  have neg := tested (sign.either (excessive offset base scale))
  have full := tested (excessive (WordInput.literal Forward.maximum) base scale)
  change test _ (Expected.excessive Vive.C.Scalar.Ordered.Runtime.Expected.maxWord) = _ at full
  simp only [Function.origin,Expected.function_,tested sub,neg,full,amount mul,amount (offset.minus mul),amount offset,
    tested sign,Option.bind_eq_bind,Option.some_bind,Runtime.shifted,Arguments.source]
  split
  · split <;> rfl
  · split
    · rfl
    · cases Vive.C.Scalar.Ordered.Runtime.shift? (a.base*a.scale) a.subtractOffset a.offset <;> rfl

end ViveProofs.Renderer.Ordered.Span
