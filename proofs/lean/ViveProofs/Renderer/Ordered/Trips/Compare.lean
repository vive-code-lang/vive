-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Trips
import ViveProofs.Renderer.Ordered.Runtime.Publish

/-! Execute the four ordered comparison arms. The ascending and
    descending cases share the exact unsigned difference and the
    checks before incrementing an inclusive count. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.C.Views.Runtime (Bindings lookup number)
open Renderer.Views.Runtime (WordAt TestAt)
variable {ctx : Bindings} {start limit first value : UInt64} {p : CountParams}

abbrev Frame (ctx : Bindings) (start limit first : UInt64) (p : CountParams) (value : UInt64) :=
  Runtime.Frame ctx start limit p.step value first p.down p.post

variable (f : Frame ctx start limit first p 0) (nz : p.step ≠ 0) (rev inc : Bool)

include f in
private theorem live_ : TestAt .specified ctx (Expected.live rev inc) (live rev inc first limit) := by
  have x : WordInput (lookup ctx) Runtime.Expected.first first := Runtime.read f.first
  have y : WordInput (lookup ctx) Runtime.Expected.limit limit := Runtime.read f.limit
  cases rev
  · exact TestAt.flag (Forward.active_eval x y)
  cases inc
  · exact Runtime.more x y
  · apply TestAt.flag
    have ok := (eval_binary .ge x.2 y.2).trans (Words.ge first limit)
    simpa [Expected.live,live,Forward.cmp,Vive.Core.IR.Cmp.eval,UInt64.le_iff_toNat_le] using ok

include f in
private theorem reverse_ : TestAt .specified ctx (Expected.reject rev) (p.down != rev) := by
  have flag : Runtime.Expected.down.eval (lookup ctx) = some (truth p.down) := Runtime.flag f.down
  apply TestAt.flag
  cases rev <;> simp only [Expected.reject,Bool.false_eq_true,↓reduceIte,Expr.eval,flag] <;> cases p.down <;> rfl

include f nz in
private theorem quotient_ : WordInput (lookup ctx) (Expected.quotient rev inc) (quotient rev inc first limit p.step) := by
  have x : WordInput (lookup ctx) Runtime.Expected.first first := Runtime.read f.first
  have y : WordInput (lookup ctx) Runtime.Expected.limit limit := Runtime.read f.limit
  have step : WordInput (lookup ctx) Runtime.Expected.step p.step := Runtime.read f.step
  cases rev
  · exact Forward.quotient_eval x y step nz
  · exact Forward.quotient_eval y x step nz

private theorem incChecked (state : Frame ctx start limit first p value) (stride : p.step ≠ 0) :
    Runtime.Body.result "count" ctx (.branch Runtime.Expected.full Runtime.Expected.failed
      (Runtime.Expected.set
        (.binary .add Runtime.Expected.k Runtime.Expected.one)
        Runtime.Expected.finish)) =
      some (complete start first p (if value == Forward.maximum then none else some (value+1))) := by
  have add : Workers.WordVal (lookup ctx) (.binary .add Runtime.Expected.k Runtime.Expected.one)
      (value+1) := (Runtime.read state.k).inc.2
  rw [Runtime.branch state.maximum,Runtime.failed,state.fresh,Runtime.Expected.set,Runtime.bind add,
    Runtime.publication (state.set _) stride]
  split <;> rfl

include f nz in
theorem compare_ :
    Runtime.Body.result "count" ctx (Expected.comparison rev inc) = some (complete start first p (comparison rev inc first limit p)) := by
  have q := quotient_ f nz rev inc
  rw [Expected.comparison,Runtime.branch (live_ f rev inc),Runtime.branch (reverse_ f rev),
    Runtime.failed,f.fresh,Runtime.publication f nz]
  unfold comparison
  by_cases enter : live rev inc first limit
  · simp only [if_pos enter]
    cases p.down != rev
    · simp only [Bool.false_eq_true,↓reduceIte,Bool.false_or]
      cases inc
      · rw [if_neg Bool.false_ne_true,Runtime.Expected.set,Runtime.bind (Runtime.inc_left q),
          Runtime.publication (f.set _) nz]
        rfl
      · rw [if_pos rfl,Runtime.Expected.set,Runtime.bind q.2,incChecked (f.set _) nz]
        rfl
    · rfl
  · simp only [if_neg enter]; rfl

end ViveProofs.Renderer.Ordered.Trips
