-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Tokens
import ViveProofs.Text.Split
import ViveProofs.CoreSyntax.StorageOp.Direct
import ViveProofs.CoreSyntax.SystemOp.Scope

/-! A structural spelling always enters the ordinary opcode resolver. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

local macro "headCases " h:ident : tactic => `(tactic| (
  have member := $h
  simp only [heads,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
))

private theorem direct (h : name ∈ heads) : CoreSyntax.StorageOp.Direct name := by
  headCases h <;> decide

private theorem structural (h : name ∈ heads) :
    resolveOrdinaryOp p d (name :: args) = resolveKeyOp p d (name :: args) := by
  headCases h <;> rfl

theorem resolve_head (h : name ∈ heads) :
    resolveOp p d (name :: args) = resolveKeyOp p d (name :: args) := by
  exact (direct h).ordinary.trans (structural h)

def ReadWord (d : OperandScope) (name : String) := ∃ i, d.index name = .ok i ∧ (d.slot i).ty = .word

private theorem selected (h : words.headD "" ∈ heads) :
    resolveOp p d words = resolveKeyOp p d words := by
  cases words with
  | nil => simp [heads] at h
  | cons n args => exact resolve_head (name:=n) h

private theorem canDecode :
    Ensures (fun op => LocalOp op → Ground (ReadWord d) words) (resolveKeyOp p d words) := by
  unfold resolveKeyOp
  dsimp only []
  split
  all_goals try simp only [malformedInstruction,ensures_throw]
  all_goals
    try simp only [bind_assoc,pure_bind]
    apply ensures_bind.mpr
    intro i bound
    readSteps
  all_goals intro local_
  all_goals simp only [LocalOp,KeyLower.keyOperand?,reduceCtorEq] at local_
  · rename_i h
    obtain ⟨ty,ne⟩ := Bool.and_eq_true_iff.mp h
    refine Ground.equal ⟨⟨i,bound,eq_of_beq ty⟩,?_⟩ (bne_iff_ne.mp ne)
    rename_i j right
    obtain ⟨b,t⟩ := CoreSyntax.SystemOp.typed_iff.mp right
    exact ⟨j,b,t.trans (eq_of_beq ty)⟩
  exact Ground.order ⟨i,bound,eq_of_beq (by assumption)⟩

theorem ground (hit : resolveOp p d words = .ok op) (here : LocalOp op) : Ground (ReadWord d) words := by
  intro h
  rw [selected h] at hit
  have proof := canDecode (p:=p) (d:=d) (words:=words)
  unfold Ensures at proof
  exact proof op hit here h

end ViveProofs.Execution.Specialization
