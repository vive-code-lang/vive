-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Encoding.Plan

/-! The whitespace predicate recognizes the stated Unicode
    ranges, including vertical tab, NEL and nonbreaking spaces. -/
namespace Vive.Core.Reference.Library.UTF8.Encoding

open Collection
open Plan (n)
open Adapter (Diagram)
def space (x : Nat) :=
  9≤x ∧ x≤13 ∨ x=32 ∨ x=133 ∨ x=160 ∨ x=5760 ∨
    8192≤x ∧ x≤8202 ∨ 8232≤x ∧ x≤8233 ∨ x=8239 ∨ x=8287 ∨ x=12288
instance (x) : Decidable (space x) := by unfold space; infer_instance
namespace Plan
private def ok : Tree Bool := .leaf true
private def miss : Tree Bool := .leaf false
private def scalar_ (word : UInt64) (tail : Tree Bool) := Diagram.branch (Question.cmp .eq n (.lit word)) ok tail
def ascii := scalar_ 32 (.branch (.cmp .lt (n-9) 5) ok miss)
def low := scalar_ 133 (scalar_ 160 (scalar_ 5760 miss))
def high := Diagram.branch (Question.cmp .lt 8202 n)
  (.branch (.cmp .le 2 (n-8232)) (scalar_ 8239 (scalar_ 8287 (scalar_ 12288 miss))) ok) ok
def test : Tree Bool := .branch (.cmp .lt n 128) ascii (.branch (.cmp .lt n 8192) low high)
def whitespace := readOnly [token] 1 (test.bind fun b => yes [Collection.bits (if b then 1 else 0)])
private theorem contains {r : Input} {b : UInt64} :
    (scalar_ b t).eval (Question.test r) ↔ code r=b.toNat ∨ t.eval (Question.test r) := by
  simp only [scalar_,Diagram.eval,Laws.eq,decide_eq_true_eq]
  change (if code r=b.toNat then true else t.eval (Question.test r))=true ↔ _
  split <;> simp_all
private theorem offset (r : Input) (x y : UInt64) (h : x.toNat+y.toNat≤2^64) :
    index r (n-(.lit x))<y.toNat ↔ x.toNat≤code r ∧ code r<x.toNat+y.toNat := by
  rw [index,Laws.evaluateSub,UInt64.toNat_sub]
  change (2^64-x.toNat+code r)%2^64 < y.toNat ↔ _
  have b : code r<2^64 := (evaluate r n).toNat_lt
  have a := x.toNat_lt
  omega
private theorem ascii_ (r : Input) : ascii.eval (Question.test r) ↔ code r=32 ∨ 9≤code r ∧ code r<14 := by
  have e := offset r 9 5 (by decide)
  change index r (n-9)<5 ↔ 9≤code r ∧ code r<14 at e
  rw [ascii,contains]
  simp [Diagram.eval,ok,miss,show index r 5=5 from rfl,e]
private theorem low_ (r : Input) : low.eval (Question.test r) ↔ code r=133 ∨ code r=160 ∨ code r=5760 := by
  simp [low,contains,miss,Diagram.eval]
private theorem high_ (r : Input) :
    high.eval (Question.test r) ↔ code r≤8202 ∨ 8232≤code r ∧ code r<8234 ∨ code r=8239 ∨ code r=8287 ∨ code r=12288 := by
  have e := offset r 8232 2 (by decide)
  change index r (n-8232)<2 ↔ 8232≤code r ∧ code r<8234 at e
  simp only [high,Diagram.eval,Laws.lt,Laws.le,decide_eq_true_eq]
  change (if 8202<code r then if 2≤index r (n-8232) then _ else _ else _)=true ↔ _
  by_cases lt : 8202<code r
  · by_cases hi : 2≤index r (n-8232)
    · rw [if_pos lt,if_pos hi]
      simp only [contains,miss,Diagram.eval,Bool.false_eq_true,or_false]
      change (code r=8239 ∨ code r=8287 ∨ code r=12288) ↔ _
      omega
    · simp [lt,hi,ok,Diagram.eval]; omega
  · simp [lt,ok,Diagram.eval]; omega
theorem member (r : Input) : test.eval (Question.test r)=decide (space (code r)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,Diagram.eval,Laws.lt,decide_eq_true_eq]
  change (if code r<128 then _ else if code r<8192 then _ else _)=true ↔ _
  unfold space
  split
  · rw [ascii_]; omega
  split
  · rw [low_]; omega
  · rw [high_]; omega
end Plan
theorem whitespace (r : Input) : Plan.whitespace.spec r=
    Laws.observed r [Plan.token] 1 (some [Value.word (if space (code r) then 1 else 0)]) := by
  unfold Plan.whitespace; rw [Laws.read,Diagram.eval_bind,Plan.member]
  simp only [decide_eq_true_eq]
  split <;> rfl

end Vive.Core.Reference.Library.UTF8.Encoding
