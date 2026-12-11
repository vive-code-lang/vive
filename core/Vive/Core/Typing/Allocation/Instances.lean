-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.AdmissionInstances
import Vive.Core.SSA.Allocation

/-! Binding call targets in the safety graph preserves the type of
    every read, whether admission reuses or rebuilds the frame. -/
namespace Vive.Core.AdmissionInstances

private theorem unchanged_call (h : Dispatch.unchanged d previous ins) :
    calls d.methods d.names [] ins symbolic = ins := by
  cases ins <;> try rfl
  rename_i op y z
  cases op <;> try rfl
  simp only [Dispatch.unchanged,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  simp [calls,ProcInstance.ofCall_empty,callTarget,Aliases.rename,h.1.1,h.1.2]

private theorem instruction_id (ins : Instr) : (ReadMap.mk id id).instruction ins = ins := by
  have slot : (ReadMap.mk id id).operand = fun _ => id := by funext r i; cases r <;> rfl
  have arg : (ReadMap.mk id id).argument = id := by funext a; cases a <;> rfl
  cases ins <;> simp [ReadMap.instruction,ReadMap.operation,slot,arg,Operation.mapOperands_identity]

theorem bindCalls_typed_reads (d : Dispatch) (bs) (p : CheckedProc) (pc : Nat) :
    ∃ r : ReadMap, r.Typed p.decl.slots.toArray ∧ (bindCalls d bs p).code[pc]? =
      (p.code.map fun ins => calls d.methods d.names bs ins (!p.decl.params.isEmpty))[pc]?.map r.instruction := by
  unfold bindCalls
  split
  · rename_i h
    obtain ⟨empty,keep⟩ := Bool.and_eq_true_iff.mp h
    have : bs = [] := List.isEmpty_iff.mp empty
    subst bs
    refine ⟨⟨id,id⟩,ReadMap.Typed.identity _,?_⟩
    change p.code[pc]? = _
    rw [Array.getElem?_map]
    by_cases inRange : pc < p.code.size
    · simp [inRange,unchanged_call (Array.all_eq_true.mp keep pc inRange),instruction_id]
    · rw [getElem?_neg p.code pc inRange]; rfl
  · exact SSA.build_typed_reads _ _ _ _ pc

theorem bindCalls_reads (d : Dispatch) (bs) (p : CheckedProc) (hit : p.code[(pc : Nat)]? = some ins) :
    ∃ r : ReadMap, r.Typed p.decl.slots.toArray ∧ (bindCalls d bs p).code[pc]? =
      some (r.instruction (calls d.methods d.names bs ins (!p.decl.params.isEmpty))) := by
  obtain ⟨r,ty,read_⟩ := bindCalls_typed_reads d bs p pc
  rw [Array.getElem?_map,hit] at read_
  exact ⟨r,ty,read_⟩

end Vive.Core.AdmissionInstances
