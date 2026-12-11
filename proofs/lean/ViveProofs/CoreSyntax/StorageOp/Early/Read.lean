-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Matcher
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

theorem lower_iff (no : ln.words.headD "" ∉ calls) :
    lowerLine records scope ids edits n d spans ln = .ok out ↔ Effect n spans ln out ln.words := by
  unfold lowerLine Effect
  generalize ln.words = ws at *
  cases ws with
  | nil => exact emitted _ _
  | cons op args =>
    have edit : op ≠ "edit.call" := by intro h; simp [calls,h] at no
    -- Follow the shared opcode tests. Only the production reader
    -- handles edit.call, which the premise excludes.
    conv => lhs; lhs; unfold_head
    conv => rhs; unfold_head
    dsimp only
    repeat' first
      | apply Cases.tag <;> intro c <;> try subst op
      | rw [dif_neg edit]
    all_goals repeat' (apply Cases.args <;> try (intro hd rest))
    -- The len field of read.place also selects an instruction.
    all_goals repeat' (apply Cases.tag <;> intro c <;> try subst hd)
    all_goals first
      | exact emitted _ _
      | exact child _
      | exact length spans _ _ _ ln out
      | rw [skip no]; exact emitted _ _

end ViveProofs.CoreSyntax.StorageOp.Early
