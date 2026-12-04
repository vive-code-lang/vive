-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Tokens
import ViveProofs.Text.Split
import ViveProofs.Text.Prefix

/-! A structural spelling always enters the ordinary opcode resolver. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

local macro "headCases " h:ident : tactic => `(tactic| (
  have member := $h
  simp only [heads,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
))

private theorem integer_eq (h : name ∈ heads) : IntFn.parse? name = none := by headCases h <;> rfl

private theorem initial_ (h : name ∈ heads) : name.toList.head? ∈ [some 'r',some 'v',some 's'] := by headCases h <;> decide

private theorem lane_eq (h : name ∈ heads) : IR.LaneOp.parse? name = none := by
  cases got : IR.LaneOp.parse? name
  · rfl
  have bad := initial_ h
  rw [(IR.LaneOp.parse?_iff ..).mp got,IR.LaneOp.spelling] at bad
  change some 'l' ∈ [some 'r',some 'v',some 's'] at bad
  simp at bad

private theorem float_eq (h : name ∈ heads) : name.startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro is_
  obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp is_
  have bad := initial_ h
  rw [eq] at bad
  change some 'f' ∈ [some 'r',some 'v',some 's'] at bad
  simp at bad

private theorem qualifier (h : name ∈ heads) : (name.splitOn ".").head! ∈ ["ref","value","stage"] := by
  change (name.splitOn (String.singleton '.')).head! ∈ _
  rw [Text.Delimited.initial ((Text.splitOn_iff name '.').mp rfl)]
  headCases h <;> decide

private theorem standard_eq (h : name ∈ heads) : (Vive.Std.Library.resolve (name.splitOn ".").head!).isOk = false := by
  have ok := qualifier h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with ok|ok|ok <;> rw [ok] <;> rfl

private theorem bank_eq (h : name ∈ heads) : ["save","restore","copy","views","cleanup"].contains name = false := by
  headCases h <;> decide

private theorem structural (h : name ∈ heads) :
    resolveOrdinaryOp p d (name :: args) = resolveKeyOrWordOp p d (name :: args) := by
  headCases h <;> rfl

theorem resolve_head (h : name ∈ heads) :
    resolveOp p d (name :: args) = resolveKeyOrWordOp p d (name :: args) := by
  cases args <;> simp only [resolveOp,integer_eq h,lane_eq h,float_eq h,standard_eq h,List.headD_cons,bank_eq h,structural h,Bool.and_false,Bool.false_eq_true,↓reduceIte,pure_bind]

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
  have bad := qualifier h
  rw [eq] at bad
  change "select" ∈ ["ref","value","stage"] at bad
  simp at bad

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
