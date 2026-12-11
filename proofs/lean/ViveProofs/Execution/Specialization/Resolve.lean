-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Tokens
import ViveProofs.Text.Split
import ViveProofs.CoreSyntax.StorageOp.Direct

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
    resolveOrdinaryOp p d (name :: args) = resolveKeyOrWordOp p d (name :: args) := by
  headCases h <;> rfl

theorem resolve_head (h : name ∈ heads) :
    resolveOp p d (name :: args) = resolveKeyOrWordOp p d (name :: args) := by
  exact (direct h).ordinary.trans (structural h)

private theorem sparse_bad (h : name ∈ heads) : resolveSparseOp records d (name :: args) = malformedInstruction (name::args) := by
  headCases h <;> rfl

private theorem buffer_bad (h : name ∈ heads) : resolveBufferOp d (name :: args) = malformedInstruction (name::args) := by
  headCases h <;> rfl

private theorem storage_bad (h : name ∈ heads) : (resolveStorageOp records d (name :: args)).isOk = false := by
  unfold resolveStorageOp
  split <;> simp only [sparse_bad h,buffer_bad h] <;> rfl

private theorem bin_bad (h : name ∈ heads) : wordBin name = none := by headCases h <;> rfl
private theorem cmp_bad (h : name ∈ heads) : wordCmp name = none := by headCases h <;> rfl

private theorem select_bad (h : name ∈ heads) (op) : name.splitOn "." ≠ ["select",op] := by
  intro eq
  have no : CoreSyntax.StorageOp.root name ≠ "select" := by headCases h <;> decide
  apply no
  rw [←CoreSyntax.StorageOp.root_iff,eq]
  rfl

private theorem from_head (h : words.headD "" ∈ heads) : (resolveStorageOp records d words).isOk = false := by
  cases words with
  | nil => simp [heads] at h
  | cons n args => exact storage_bad (name:=n) (args:=args) h

theorem word_bad (h : words.headD "" ∈ heads) : (resolveWordOp p d words).isOk = false := by
  have stop := from_head (records:=p.records) (d:=d) h
  unfold resolveWordOp
  dsimp only []
  split
  all_goals try simp only [List.headD_cons] at h
  all_goals try simp only [bin_bad h,cmp_bad h,stop]
  · simp [heads] at h
  split
  · rename_i bad
    exact (select_bad h _ bad).elim
  exact stop

def ReadWord (d : OperandScope) (name : String) := ∃ i, d.index name = .ok i ∧ (d.slot i).ty = .word

private theorem selected (h : words.headD "" ∈ heads) :
    resolveOp p d words = resolveKeyOrWordOp p d words := by
  cases words with
  | nil => simp [heads] at h
  | cons n args => exact resolve_head (name:=n) h

private theorem canDecode (h : words.headD "" ∈ heads) :
    Ensures (fun op => LocalOp op → Ground (ReadWord d) words) (resolveKeyOrWordOp p d words) := by
  have bad := word_bad (p:=p) (d:=d) h
  unfold resolveKeyOrWordOp
  dsimp only []
  split
  case h_7 =>
    unfold Ensures
    intro op hit
    rw [hit] at bad
    contradiction
  all_goals
    clear bad h
    try simp only [bind_assoc,pure_bind]
    apply ensures_bind.mpr
    intro i bound
    repeat' readStep
  all_goals intro local_
  all_goals simp only [LocalOp,KeyLower.keyOperand?,reduceCtorEq] at local_
  apply Ground.order
  exact ⟨i,bound,eq_of_beq (by assumption)⟩

theorem ground (hit : resolveOp p d words = .ok op) (here : LocalOp op) : Ground (ReadWord d) words := by
  intro h
  rw [selected h] at hit
  have proof := canDecode (p:=p) (d:=d) h
  unfold Ensures at proof
  exact proof op hit here h

end ViveProofs.Execution.Specialization
