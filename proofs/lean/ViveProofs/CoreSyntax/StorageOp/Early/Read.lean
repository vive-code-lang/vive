-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Early.Effect

/-! Exact effects of the production slice pass on non-call
    instructions, including source location and resolved types. -/
namespace ViveProofs.CoreSyntax.StorageOp.Early
open Vive.Core ExclusiveSlices

private theorem skip (no : ws.headD "" ∉ calls) : lowerLine.lowerCall scope ids n d spans ln ws = .ok ln := by
  unfold lowerLine.lowerCall
  rcases ws with _ | ⟨cmd,_ | ⟨target,args⟩⟩ <;> try rfl
  simp [calls] at no
  simp [no.1,no.2.2.1,no.2.2.2,pure,Except.pure]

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
  split
  case h_1 => simp [Effect,pure,Except.pure,eq_comm]
  case h_2 => simp [calls] at no
  case h_3 | h_4 | h_5 | h_6 =>
    simp only [Effect,Header.bind_iff,get,ChildUse,call,pure,Except.pure,Except.ok.injEq]
    simp [eq_comm]
  case h_7 | h_8 => exact length spans _ _ _ ln out
  case h_9 => rw [skip no]; simp_all [Effect,eq_comm]

end ViveProofs.CoreSyntax.StorageOp.Early
