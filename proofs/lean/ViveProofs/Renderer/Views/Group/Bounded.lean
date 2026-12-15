-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Words.Snapshots

/-! Establish extent claims from the actual C header expression.
    With index < stop and index ≤ extent, both differences are
    exact. Comparing the remaining trips with the remaining bytes
    then proves stop ≤ extent for the saved input. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Bounded)
open C.Views.Counted (operand constant)
open Workers (WordVal)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)} (cur : Current im notes policy scope m f start pc s cs loc mode)
variable {idx bound : C.Scalar.Place} {i j : Nat} {x n : UInt64}

private def bounds (vars : C.Views.Vars) (j : Nat) (views : List C.Scalar.Place) : Gates :=
  views.filterMap fun v => (C.Views.view? vars v).map (·,j)

private theorem size_ (x n k : UInt64) (more : x < n) (room : x ≤ k) (distance : n-x ≤ (k-x)/1) : n.toNat ≤ k.toNat := by
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_div,UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt more),
    UInt64.toNat_sub_of_le _ _ room] at distance
  change _ ≤ (k.toNat-x.toNat)/1 at distance
  rw [UInt64.lt_iff_toNat_lt] at more
  rw [UInt64.le_iff_toNat_le] at room
  omega

include cur in
private theorem valid (left : WordVal (C.Views.lookup f.worker.vars cs) (operand idx) x)
    (right : WordVal (C.Views.lookup f.worker.vars cs) (operand bound) n)
    (limit : Range.word start j = n.toNat) (available : ∀ v ∈ vs, Available f v) :
    let expr := (Bounded.Check.mk idx bound vs).test
    ∃ b, Renderer.Test (C.Views.lookup f.worker.vars cs) expr b ∧
      (b = true → x < n ∧ Allowed (bounds f.worker.vars j vs) start) := by
  induction vs with
  | nil => exact ⟨_,(asWord left).lt (asWord right),fun e => ⟨of_decide_eq_true e,rfl⟩⟩
  | cons v vs ih =>
    obtain ⟨b,prior,ok⟩ := ih (fun _ h => available _ (.tail _ h))
    obtain ⟨k,len,view,reads,whole⟩ := lengthRetained cur (available v (.head _))
    have room := (asWord left).le (asWord reads)
    have trips := (eval_binary .sub right left).trans (Words.sub n x)
    have suffix := (eval_binary .sub reads left).trans (Words.sub len x)
    have one : WordVal (C.Views.lookup f.worker.vars cs) (constant 1) 1 := eval_literal (word_range _)
    have count := (eval_binary .div suffix one).trans (Words.Division.quotient (by decide))
    refine ⟨_,eval_and (eval_and prior room) ((asWord trips).le (asWord count)),?_⟩
    intro yes
    obtain ⟨test_,cap⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨first,used⟩ := Bool.and_eq_true_iff.mp test_
    obtain ⟨more,earlier⟩ := ok first
    have fits : holds start (k,j) := by
      apply decide_eq_true
      rw [limit,whole]
      exact size_ x n len more (of_decide_eq_true used) (of_decide_eq_true cap)
    refine ⟨more,?_⟩
    simpa [Allowed,bounds,view,fits] using earlier

include cur in
theorem bounded (h : BoundedCheck f d i j) (a : readArg s (.reg i) = .ok x) (b : readArg s (.reg j) = .ok n) :
    ∃ l, d.choose (C.Views.lookup f.worker.vars cs) = some l ∧
      (l = d.edges.yes ∨ l = d.edges.no) ∧ Allowed (C.Views.offered f.worker.vars l (.bounded d)) start := by
  have same := h.limit.kept (cur.history.preserves h.limit) (h.limit.seed (.head [])) f.found
  have limit := (Range.word_eq same).symm.trans (Range.seen b)
  have left := Views.cell h.index (cur.wideWord h.index a)
  have right := Views.cell h.bound (cur.wideWord h.bound b)
  obtain ⟨flag,matches_,ok⟩ := valid cur left right limit h.views
  have test_ : C.Views.test (C.Views.lookup f.worker.vars cs) d.cond_ = some flag := by rw [h.exact_]; exact condition matches_
  cases flag with
  | false =>
    refine ⟨_,by simp [Bounded.choose,test_],.inr rfl,?_⟩
    simp [C.Views.offered,Ne.symm h.distinct,Allowed]
  | true =>
    refine ⟨_,by simp [Bounded.choose,test_],.inl rfl,?_⟩
    simpa [C.Views.offered,Bounded.claims,h.proposed,Bounded.Check.claims,h.bound,bounds] using (ok rfl).2
end ViveProofs.Renderer.Views.Group
