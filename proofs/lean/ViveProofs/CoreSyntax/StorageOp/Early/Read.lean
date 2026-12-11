-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Early.Effect

/-! Exact effects of the production slice pass on non-call
    instructions, including source location and resolved types. -/
namespace ViveProofs.CoreSyntax.StorageOp.Early
open Vive.Core ExclusiveSlices

private theorem get : lowerLine.get spans k = .ok c ↔ First spans Child.name k c := by
  unfold lowerLine.get
  rw [←first_iff]
  cases spans.find? (·.name == k) <;> simp [Option.elim,pure,Except.pure,throw]

private theorem length (spans : List Child) (name dst : String) (rest : List String) (src out : Line) :
    (if let some c := spans.find? (·.name == name) then (pure {src with content := ["set",dst,c.count] ++ rest} : Result Line)
      else pure src) = .ok out ↔ measure spans name dst rest src out := by
  have absent : spans.find? (·.name == name) = none ↔ ∀ c ∈ spans, c.name ≠ name := by simp
  simp only [measure,ChildUse,←first_iff,←absent]
  cases spans.find? (·.name == name) <;> simp [pure,Except.pure,eq_comm]

theorem lower_iff (no : ln.words.headD "" ∉ calls) :
    lowerLine records scope ids edits n d spans ln = .ok out ↔ Effect n spans ln out ln.words := by
  unfold lowerLine
  generalize ln.words = ws at *
  rcases ws with _ | ⟨cmd,args⟩
  · simp [Effect,pure,Except.pure,eq_comm]
  change cmd ∉ calls at no
  dsimp only
  split <;> simp [calls] at no
  all_goals
    try unfold lowerLine.indexed
    try split
  all_goals first
    | exact length spans _ _ _ ln out
    | simp only [Effect,Header.bind_iff,get,ChildUse,call,pure,Except.pure,Except.ok.injEq]
      simp_all [eq_comm]

theorem idle (h : Inert ln) : lowerLine records scope ids edits n d [] ln = .ok ln := by
  rw [lower_iff h.1]
  have no := h.2
  unfold Effect
  generalize ln.words = ws at *
  split <;> first | rfl | exact .inr ⟨by simp,rfl⟩ | simp [verbs,Kind.verb] at no

end ViveProofs.CoreSyntax.StorageOp.Early
