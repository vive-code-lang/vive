-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Requests
import Vive.Core.Instantiation.ReachProof

/-! The direct key requests are selected in instruction order at reachable sites with the type arguments of the particular worker instance. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

theorem worker_operand (h : workerOperand? ins = some op) : keyOperand? ins = some op := by
  unfold workerOperand? at h
  split at h <;> (try split at h) <;> first | contradiction | exact h

/-- Preserve refusals in source order and omit the primitive word comparison. -/
def keepEvent : Result Key → Bool
  | .ok k => !(k == (.compare,.word) || k == (.equal,.word))
  | .error _ => true

/-- A direct key operation in the input worker, before structural
    expansion. External declarations contribute no instructions. -/
def Site (q : CheckedProc) (operand : Operand) (select := keyOperand?) :=
  q.LocalBody ∧ ∃ pc ins, ProcFlow.Visited q.code pc ∧ q.code[pc]? = some ins ∧ select ins = some operand

theorem Site.source (s : Site q operand workerOperand?) : Site q operand := by
  obtain ⟨loc,pc,ins,live,row,use_⟩ := s
  exact ⟨loc,pc,ins,live,row,worker_operand use_⟩

def Parameter (q : CheckedProc) (bindings : List (String × Ty)) (operand : Operand) (key : Key) :=
  operand.1 = key.1 ∧
    (Check.slotAt q.decl operand.2).ty.subst bindings = if operand.1.isBorrowedOp then .ref key.2 else key.2

theorem argument_iff (q : CheckedProc) (bindings) (operand : Operand) (key : Key) :
    argument q bindings operand.1 operand.2 = .ok key ↔ Parameter q bindings operand key := by
  obtain ⟨k,i⟩ := operand
  obtain ⟨s,t⟩ := key
  unfold argument Parameter
  dsimp only
  generalize (Check.slotAt q.decl i).ty.subst bindings = v
  split
  · split
    · simp [*,pure,Except.pure]
    · constructor
      · intro bad; cases bad
      rename_i notRef
      rintro ⟨_,hit⟩
      exact (notRef t hit).elim
  simp [pure,Except.pure,bind,Except.bind]

def Instantiates (p : Checked) (i : ProcInstance) (key : Key) :=
  keepEvent (.ok key) ∧ ∃ q, p.procedure i.name = .ok q ∧ ∃ op, Site q op workerOperand? ∧ Parameter q (q.decl.params.zip i.types) op key

def Direct (p : Checked) (all : List ProcInstance) (key : Key) := ∃ i ∈ all, Instantiates p i key

abbrev scans (q : CheckedProc) := q.code.any (fun ins => (keyOperand? ins).isSome)

theorem Site.scans (s : Site q operand) : KeyRequests.scans q := by
  obtain ⟨_,pc,ins,_,read,hit⟩ := s
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp read
  exact Array.any_eq_true.mpr ⟨pc,hi,by rw [hit]; rfl⟩

/-- Fusing the key projection with selection saves the list of all
    reachable instructions and preserves the entire ordered result. -/
theorem operands_eq (q : CheckedProc) :
    operands q = q.reachable.map (List.filterMap fun row => workerOperand? row.1) := by
  unfold operands CheckedProc.reachable CheckedProc.filterMapReachable
  cases q.bodyFlow
  · rfl
  simp only [bind,Except.bind,pure,Except.pure,Except.map,Except.ok.injEq]
  rw [ProcFlow.selectLive_eq,ProcFlow.selectLive_eq,List.filterMap_filterMap]
  congr 1
  funext pc
  split <;> rfl

theorem operands_iff (found : operands q = .ok ops) : op ∈ ops ↔ Site q op workerOperand? := by
  rw [operands_eq] at found
  cases hit : q.reachable <;> rw [hit] at found
  · cases found
  cases found
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨ins,pc⟩,mem,key⟩
    obtain ⟨loc,vis,read⟩ := (CheckedProc.reachable_iff hit).mp mem
    exact ⟨loc,pc,ins,vis,read,key⟩
  rintro ⟨loc,pc,ins,vis,read,key⟩
  exact ⟨(ins,pc),(CheckedProc.reachable_iff hit).mpr ⟨loc,vis,read⟩,key⟩

theorem operands_length (found : operands q = .ok ops) : ops.length ≤ q.code.size := by
  unfold operands CheckedProc.filterMapReachable at found
  by_cases local_ : q.LocalBody
  · rw [CheckedProc.bodyFlow_local local_] at found
    obtain ⟨f,read,done⟩ := bind_ok found
    cases done
    have size := (ProcFlow.mask_exact read).1
    rw [ProcFlow.selectLive_eq]
    exact Nat.le_trans (List.length_filterMap_le ..) (by simp [size])
  rw [CheckedProc.bodyFlow_callback local_] at found
  simp only [bind,Except.bind,ProcFlow.selectLive_eq] at found
  cases found
  exact Nat.zero_le _

end ViveProofs.Cost.KeyRequests
