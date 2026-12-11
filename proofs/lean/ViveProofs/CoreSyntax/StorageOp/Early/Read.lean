-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Early.Effect

/-! Exact effects of the production slice pass on non-call
    instructions, including source location and resolved types. -/
namespace ViveProofs.CoreSyntax.StorageOp.Early
open Vive.Core ExclusiveSlices

private theorem get : lowerLine.get spans k = .ok c ↔ First spans Child.name k c := by
  unfold lowerLine.get
  rw [←first_iff]
  cases spans.find? (·.name == k) <;> simp [Option.elim,pure,Except.pure,throw]

private theorem emitted (src out : Line) : (pure src : Result Line) = .ok out ↔ out = src :=
  ⟨fun e => (Except.ok.inj e).symm,fun e => congrArg Except.ok e.symm⟩

private theorem child (emit : Child → Line) :
    (lowerLine.get spans k >>= fun c => pure (emit c)) = .ok out ↔ ChildUse spans k emit out := by
  simp only [Header.bind_iff,get,emitted,ChildUse]

private theorem length (spans : List Child) (name dst : String) (rest : List String) (src out : Line) :
    (if let some c := spans.find? (·.name == name) then (pure {src with content := ["set",dst,c.count] ++ rest} : Result Line)
      else pure src) = .ok out ↔ measure spans name dst rest src out := by
  have absent : spans.find? (·.name == name) = none ↔ ∀ c ∈ spans, c.name ≠ name := by simp
  simp only [measure,ChildUse,←first_iff,←absent]
  cases spans.find? (·.name == name) <;> simp [pure,Except.pure,eq_comm]

private theorem excluded {op key : String} {ops : List String} (no : op ∉ ops) (entry : key ∈ ops) :
    op ≠ key := fun eq => no (eq.symm ▸ entry)

theorem lower_iff (no : ln.words.headD "" ∉ calls) :
    lowerLine records scope ids edits n d spans ln = .ok out ↔ Effect n spans ln out ln.words := by
  unfold lowerLine Effect
  generalize ln.words = ws at *
  rcases ws with _ | ⟨op,args⟩
  · exact emitted _ _
  change op ∉ calls at no
  conv => lhs; lhs; dsimp only; unfold_head
  conv => rhs; unfold_head
  dsimp only
  -- Only the reader has call cases. All other opcode tests agree.
  repeat' first
    | apply Cases.tag <;> intro c <;> try subst op
    | rw [dif_neg (excluded no (by decide))]
  -- Exchange and swap share their operand reader.
  all_goals try delta lowerLine.indexed
  all_goals conv => lhs; lhs; dsimp only; unfold_head
  all_goals repeat' (apply Cases.args <;> try (intro hd rest))
  all_goals repeat' (apply Cases.tag <;> intro c <;> try subst hd)
  all_goals first
    | exact emitted _ _
    | exact child _
    | exact length spans _ _ _ ln out

theorem idle (h : Inert ln) : lowerLine records scope ids edits n d [] ln = .ok ln := by
  unfold Inert at h
  unfold lowerLine
  generalize ln.words = ws at *
  rcases ws with _ | ⟨op,args⟩
  · rfl
  change op ∉ calls ∧ op ∉ verbs at h
  conv => lhs; dsimp only; unfold_head
  simp [calls,verbs,Kind.verb] at h
  simp only [h,↓reduceDIte]
  repeat' first | rfl | (split <;> try subst op)

end ViveProofs.CoreSyntax.StorageOp.Early
