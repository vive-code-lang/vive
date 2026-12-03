-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Trips.Compare

/-! The equality test takes at most one iteration. The inequality
    test checks direction and exact divisibility before calculating
    the unique count that reaches the bound. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (WordAt TestAt)
variable {ctx : Bindings} {start limit first : UInt64} {p : CountParams}
variable (f : Frame ctx start limit first p 0) (nz : p.step ≠ 0)

private theorem putFlag (h : Renderer.Test (lookup ctx) e b) :
    Runtime.Body.result "count" ctx (Runtime.Expected.set e body) =
      Runtime.Body.result "count" ((.name "k",number (if b then 1 else 0))::ctx) body := by
  rw [Runtime.Body.result,Runtime.Expected.set,Body.eval,h]
  cases b <;> rfl

include f nz in
theorem equal_ : Runtime.Body.result "count" ctx (Expected.arm .equal) =
    some (complete start first p (some (if first = limit then 1 else 0))) := by
  have eq : Renderer.Test (lookup ctx) (.binary .eq Runtime.Expected.first Runtime.Expected.limit) (first == limit) :=
    Words.cmp .eq (Runtime.read f.first).2 (Runtime.read f.limit).2
  rw [Expected.arm,putFlag eq,Runtime.publication (f.set _) nz]
  simp only [beq_iff_eq]
  rfl

private theorem accepts {x y : Expr} {a b : UInt64} (u : WordInput (lookup ctx) x a) (v : WordInput (lookup ctx) y b) :
    TestAt .specified ctx (.binary .ne x y) (a != b) := by
  apply TestAt.flag
  rw [eval_binary .ne u.2 v.2]
  change some (truth (CType.u64.convert a.toNat != CType.u64.convert b.toNat)) = _
  rw [Workers.word_cast,Workers.word_cast]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [←UInt64.toNat_inj]; omega

include f in
private theorem wrong : TestAt .specified ctx Expected.mismatch (p.down != decide (limit < first)) := by
  have sign : Runtime.Expected.down.eval (lookup ctx) = some (truth p.down) := Runtime.flag f.down
  have more : (Expr.binary .gt Runtime.Expected.first Runtime.Expected.limit).eval (lookup ctx) = some (truth (limit.toNat < first.toNat)) :=
    (eval_binary .gt (Runtime.read f.first).2 (Runtime.read f.limit).2).trans (Words.gt first limit)
  apply TestAt.flag
  rw [Expected.mismatch,Expr.eval,sign,more]
  simp only [UInt64.lt_iff_toNat_lt]
  cases p.down <;> cases decide (limit.toNat < first.toNat) <;> rfl

include f in
private theorem moved (d : UInt64) : Frame ((.name "distance",number d)::ctx) start limit first p 0 :=
  ⟨f.first,f.start,f.limit,f.step,f.down,f.post,f.k,f.fresh⟩

include f nz in
theorem different : Runtime.Body.result "count" ctx Expected.seek = some (complete start first p (seek first limit p)) := by
  let get := lookup ctx
  let d := delta p.down first limit
  let env := (.name "distance",number d)::ctx
  have x : WordInput get Runtime.Expected.first first := Runtime.read f.first
  have y : WordInput get Runtime.Expected.limit limit := Runtime.read f.limit
  have diff : WordInput get Expected.diff d := select (Runtime.flag f.down) (x.minus y) (y.minus x)
  have post := moved f d
  have distance : WordInput (lookup env) Expected.distance d := Runtime.read rfl
  have step : WordInput (lookup env) Runtime.Expected.step p.step := Runtime.read post.step
  have raw := (eval_binary .rem distance.2 step.2).trans (Words.Division.remainder nz)
  have test_ := WordAt.flag raw
  have count := distance.div step nz
  rw [Expected.seek,Runtime.branch (accepts x y),Runtime.branch (wrong f),Runtime.bind diff.2,
    Runtime.branch test_,Runtime.Expected.set,Runtime.bind count.2,Runtime.publication (post.set _) nz,
    Runtime.publication f nz,Runtime.failed,Runtime.failed,post.fresh,f.fresh]
  unfold seek
  simp only [bne_iff_ne,Bool.or_eq_true]
  dsimp only [d]
  by_cases same : first = limit
  · simp [same,complete,Vive.C.Scalar.Ordered.Trips.finish]
  · simp only [if_neg same,if_pos same]
    by_cases mismatch : p.down ≠ decide (limit < first)
    · simp [mismatch,complete]
    · simp only [mismatch,false_or,if_false]
      split <;> rfl

end ViveProofs.Renderer.Ordered.Trips
