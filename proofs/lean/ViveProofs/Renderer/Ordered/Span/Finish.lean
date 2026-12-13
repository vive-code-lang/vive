-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Span.Origin
import ViveProofs.Renderer.Ordered.Span.Geometry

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

private theorem cells (a : Arguments) (size : UInt64) (nz : a.count.toNat > 0) (pos : a.step ≠ 0) :
    a.count ≤ size / a.step ↔ distance a + a.step.toNat ≤ size.toNat := by
  have h := Runtime.unscaled a.count a.step size
  have n : (a.count.toNat-1).succ = a.count.toNat := by omega
  rw [distance,←Nat.succ_mul,n]
  simpa [pos] using h

private theorem ascending (a : Arguments) (k : UInt64) (nz : a.count.toNat > 0)
    (small : k ≤ a.extent) (dir : a.down = false) (stride : a.width = a.step) (positive : a.step ≠ 0) :
    decide (a.count ≤ (a.extent-k) / a.step) = a.within k := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, cells a _ nz positive, admitted nz, bound, room, dir,
    Bool.false_eq_true, ↓reduceIte, stride, UInt64.toNat_sub_of_le _ _ small]
  rw [UInt64.le_iff_toNat_le] at small
  omega

/-- A wrapped exclusive end is smaller than one cell, so the
    nonempty count also rules out overflow of the addition. -/
private theorem descending (a : Arguments) (k : UInt64) (nz : a.count.toNat > 0)
    (dir : a.down = true) (stride : a.width = a.step) (positive : a.step ≠ 0) :
    (decide (k+a.step ≤ a.extent) && decide (a.count ≤ (k+a.step) / a.step)) = a.within k := by
  have key := UInt64.toNat_lt k
  have wide := UInt64.toNat_lt a.step
  have limit := UInt64.toNat_lt a.extent
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, cells a _ nz positive, admitted nz, bound, room, dir,
    ↓reduceIte, stride, UInt64.le_iff_toNat_le, UInt64.toNat_add]
  omega

theorem finish (a : Arguments) (k : UInt64) (nz : a.count.toNat > 0) :
    let ctx := (.name "first",number k)::a.inputs
    Expected.function_.finish.eval .specified ctx = some (a.within k,ctx) := by
  let ctx := (.name "first",number k)::a.inputs
  let get := lookup ctx
  have first : WordInput get Vive.C.Scalar.Ordered.Runtime.Expected.first k := Runtime.read rfl
  have extent : WordInput get Expected.extent a.extent := Runtime.read rfl
  have width : WordInput get Expected.width a.width := Runtime.read rfl
  have count : WordInput get Expected.count a.count := Runtime.read rfl
  have step : WordInput get Expected.step a.step := Runtime.read rfl
  have down : Expected.down.eval get = some (truth a.down) := Runtime.flag rfl
  have remaining : WordInput get Expected.tail (a.extent-k) := extent.minus first
  have high : TestAt .specified ctx Expected.outside (a.extent < k) := Runtime.more first extent
  have test : TestAt .specified ctx Expected.consecutive (a.width == a.step && a.step != 0) :=
    (TestAt.flag (Words.cmp .eq width.2 step.2)).both (WordAt.flag step.2)
  change (Body.branch _ _ _).eval .specified ctx = some (a.within k,ctx)
  rw [test.branch]
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    have dir : TestAt .specified ctx Expected.down a.down := TestAt.flag down
    rw [dir.branch]
    cases direction : a.down
    · simp only [Bool.false_eq_true,↓reduceIte,high.branch]
      by_cases late : a.extent < k
      · simp [late,Arguments.within,Arguments.missing]
        rfl
      have full : TestAt .specified ctx (Expected.full Expected.tail) (a.count ≤ (a.extent-k) / a.step) :=
        WordAt.le count.2 (remaining.div step h.2).2
      simp only [late,decide_false,Bool.false_eq_true,↓reduceIte,full.ret,
        ascending a k nz (UInt64.not_lt.mp late) direction h.1 h.2]
    · have stop := first.plus step
      have full : TestAt .specified ctx Expected.backward (k+a.step ≤ a.extent && a.count ≤ (k+a.step)/a.step) :=
        (WordAt.le stop.2 extent.2).both (WordAt.le count.2 (stop.div step h.2).2)
      simp only [↓reduceIte,full.ret,descending a k nz direction h.1 h.2]
  have miss : TestAt .specified ctx (.orElse Expected.outside Expected.incomplete) (a.missing k) :=
    high.either (Runtime.more width remaining)
  have within : TestAt .specified ctx Expected.within (a.enough k) := by
    have room : WordInput get Expected.room (a.room k) := select down first (remaining.minus width)
    have zero := WordAt.isZero step.2
    by_cases h : a.step = 0
    · simp only [h,beq_self_eq_true] at zero
      simpa [Arguments.enough,Expected.within,h] using skip zero
    · have le := TestAt.flag (Words.cmp .le count.dec.2 (room.div step h).2)
      exact zero.either le
  simp only [miss.branch,within.ret,Arguments.within]
  cases a.missing k <;> rfl

theorem evaluated (c : Checked header) (a : Arguments) : c.run a = some a.accepts := by
  have count : WordInput (lookup a.inputs) Expected.count a.count := Runtime.read rfl
  have empty : test a.inputs Expected.function_.empty = some (a.count == 0) := tested (WordAt.isZero count.2)
  simp only [Checked.run,c.same,c.lib.accepted.1,Function.call,empty,Option.bind_eq_bind,Option.some_bind,first,Arguments.accepts]
  cases empty_ : a.count == 0
  · have nz : a.count.toNat > 0 := by
      have ne := beq_eq_false_iff_ne.mp empty_
      exact Nat.pos_of_ne_zero fun h => ne (UInt64.toNat_inj.mp h)
    cases a.source <;> first | rfl | simp [finish _ _ nz]
  · rfl

end ViveProofs.Renderer.Ordered.Span
