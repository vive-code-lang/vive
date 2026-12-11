-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Operands
import Vive.Core.Check.Origin
import Vive.Core.SSA.Allocation

/-! The physical frame stores the same opcode with type-preserving
    read renaming. Local literal interning keeps those types intact. -/
namespace Vive.Core.Admission

private theorem build_before (d : Proc) (code : Array Instr) (calls : SSA.Signatures) :
    SSA.build (beforePromising d) code calls = SSA.build d code calls := by
  have ty (s : Slot) : (unpool s).ty = s.ty := by unfold unpool; split <;> rfl
  have live (s : Slot) : (unpool s).live = s.live := by unfold unpool; split <;> rfl
  have home (s : Slot) : (unpool s).placeHome = s.placeHome := by unfold unpool; split <;> rfl
  refine SSA.build_layout ?_ ?_ ?_ rfl ?_ rfl rfl
  · funext i
    have t (d : Proc) : Slot.typeAt? d.slots.toArray i = (d.slots.map (·.ty))[i]? := by simp [Slot.typeAt?]
    rw [t,t]
    simp only [beforePromising,Proc.slots,List.map_append,List.map_map,Function.comp_def,ty]
  · simp [SSA.scopedReads,beforePromising,Proc.slots,Function.comp_def,ty,home]
  · simp [beforePromising,Proc.slots,List.map_toArray,Function.comp_def,live]
  apply Thunk.ext
  unfold SSA.Builder.cleanup ValueInputs.cleanup ValueInputs.clearing ValueInputs.bankSlot
  simp [beforePromising,Proc.slots,ValueInputs.retained,List.zipIdx_append,List.zipIdx_map,
    List.filterMap_map,Function.comp_def,ty]

/-- Literal pooling and inherited promises commute with SSA construction. -/
theorem Origin.Frame.constructed {o : Origin} (f : o.Frame q b) : q.graph = SSA.build q.decl b.code o.batch.signatures := by
  rw [f.graph,←build_before q.decl,f.decl,build_before]

/-- Read homes in the allocated instructions have the types declared
    by the worker returned to the caller. -/
theorem Origin.Frame.typed_reads {o : Origin} (f : o.Frame q b) (pc : Nat) :
    ∃ r : ReadMap, r.Typed q.decl.slots.toArray ∧ q.code[pc]? = b.code[pc]?.map r.instruction := by
  rw [CheckedProc.code,f.constructed]
  exact SSA.build_typed_reads _ _ _ _ pc

theorem Origin.Frame.reads {o : Origin} (f : o.Frame q b) (pc : Nat) :
    ∃ r : ReadMap, q.code[pc]? = b.code[pc]?.map r.instruction := by
  obtain ⟨r,_,same⟩ := f.typed_reads pc
  exact ⟨r,same⟩

end Vive.Core.Admission

namespace Vive.Core
open Typing

theorem ReadMap.original {r : ReadMap} {pc : Nat} {out : Array Instr} (eq : out[pc]? = (code : Array Instr)[pc]?.map r.instruction)
    (present : (out : Array Instr)[(pc : Nat)]? = some (.step op y n)) :
    ∃ orig, code[pc]? = some (.step orig y n) ∧ op = r.operation orig := by
  obtain ⟨ins,hit,moved⟩ := Option.map_eq_some'.mp (eq.symm.trans present)
  cases ins <;> try contradiction
  cases moved
  exact ⟨_,hit,rfl⟩

/-- Recover the checked candidate instruction, including both exact
    continuation PCs, and transport its declarative operand typing. -/
theorem Admission.Origin.Frame.allocated {o : Admission.Origin} (f : o.Frame q b)
    (hit : q.code[(pc : Nat)]? = some (.step op y n)) :
    ∃ r : ReadMap, ∃ orig, b.code[pc]? = some (.step orig y n) ∧ r.Typed q.decl.slots.toArray ∧
      op = r.operation orig := by
  obtain ⟨r,typed,eq⟩ := f.typed_reads pc
  obtain ⟨orig,read,moved⟩ := ReadMap.original eq hit
  exact ⟨r,orig,read,typed,moved⟩

theorem Admission.Origin.Frame.operands {o : Admission.Origin} (f : o.Frame q b)
    (hit : q.code[(pc : Nat)]? = some (.step op y n))
    (typed : ∀ orig, b.code[pc]? = some (.step orig y n) → HasOperands (env p q.decl plan) orig) :
    HasOperands (env p q.decl plan) op := by
  obtain ⟨_,_,read,types,rfl⟩ := f.allocated hit
  exact (typed _ read).remap types

theorem SSA.build_operands (hit : (build d code calls kept).frame[(pc : Nat)]? = some (.step op y n))
    (typed : ∀ orig, code[pc]? = some (.step orig y n) → HasOperands (env p d plan) orig) :
    HasOperands (env p d plan) op := by
  obtain ⟨r,types,eq⟩ := build_typed_reads d code calls kept pc
  obtain ⟨_,read,rfl⟩ := ReadMap.original eq hit
  exact (typed _ read).remap types

end Vive.Core
