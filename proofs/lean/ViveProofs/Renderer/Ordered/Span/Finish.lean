-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Span.Origin

/-! The last-address check uses the available space in the direction
    of travel. A zero step admits the same address at every lap. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Span
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (TestAt WordAt)
variable {ctx : Bindings} {x y : Expr}

private theorem skip (h : TestAt .specified ctx x true) : TestAt .specified ctx (.orElse x y) true := by
  obtain ⟨v,ran,nz⟩ := h
  have same : v.val ≠ 0 := by simpa using nz
  refine TestAt.flag ?_
  simp [Expr.eval,ran,same]

private theorem tail (a : Arguments) (k : UInt64) :
    let ctx := (.name "first",number k)::a.inputs
    TestAt .specified ctx Expected.missing (a.missing k) ∧ TestAt .specified ctx Expected.within (a.enough k) := by
  let ctx := (.name "first",number k)::a.inputs
  let get := lookup ctx
  have first : WordInput get Vive.C.Scalar.Ordered.Runtime.Expected.first k := Runtime.read rfl
  have extent : WordInput get Expected.extent a.extent := Runtime.read rfl
  have width : WordInput get Expected.width a.width := Runtime.read rfl
  have count : WordInput get Expected.count a.count := Runtime.read rfl
  have step : WordInput get Expected.step a.step := Runtime.read rfl
  have down : Expected.down.eval get = some (truth a.down) := Runtime.flag rfl
  have remaining : WordInput get Expected.tail (a.extent-k) := extent.minus first
  have bound := (Runtime.more first extent).either (Runtime.more width remaining)
  refine ⟨bound,?_⟩
  have room : WordInput get Expected.room (a.room k) := select down first (remaining.minus width)
  have zero := WordAt.isZero step.2
  by_cases h : a.step = 0
  · simp only [h,beq_self_eq_true] at zero
    simpa [Arguments.enough,Expected.within,h] using skip zero
  · have le := TestAt.flag (Words.cmp .le count.dec.2 (room.div step h).2)
    exact zero.either le

theorem finish (a : Arguments) (k : UInt64) :
    let ctx := (.name "first",number k)::a.inputs
    Expected.function_.finish.eval .specified ctx = some (a.within k,ctx) := by
  obtain ⟨miss,within⟩ := tail a k
  simp only [Expected.function_,miss.branch,within.ret,Arguments.within]
  cases a.missing k <;> rfl

theorem evaluated (c : Checked header) (a : Arguments) : c.run a = some a.accepts := by
  have count : WordInput (lookup a.inputs) Expected.count a.count := Runtime.read rfl
  have empty : test a.inputs Expected.function_.empty = some (a.count == 0) := tested (WordAt.isZero count.2)
  simp only [Checked.run,c.same,c.lib.accepted.1,Function.call,empty,Option.bind_eq_bind,Option.some_bind,first,Arguments.accepts]
  cases a.count == 0
  · cases a.source <;> first | rfl | simp [finish]
  · rfl

end ViveProofs.Renderer.Ordered.Span
