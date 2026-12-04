-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Operands
import Vive.Core.Check.Origin

/-! The physical frame stores the same opcode with type-preserving
    read renaming. Local literal interning keeps those types intact. -/
namespace Vive.Core.Admission

private def types (d : Proc) := d.slots.map (fun s => s.ty)

private theorem original (d : Proc) : types (beforePromising d) = types d := by
  have eq (s : Slot) : (unpool s).ty = s.ty := by unfold unpool; split <;> rfl
  simp only [types,beforePromising,Proc.slots,List.map_append,List.map_map,Function.comp_def,eq]

private theorem typeAt (d : Proc) (i) : ReadMap.typeAt d.slots.toArray i = (types d)[i]? := by
  simp [ReadMap.typeAt,types]

/-- Read homes in the allocated instructions have the types declared
    by the worker returned to the caller. -/
theorem Origin.Frame.typed_reads {o : Origin} (f : o.Frame q b) (pc : Nat) :
    ∃ r : ReadMap, r.Typed q.decl.slots.toArray ∧ q.code[pc]? = b.code[pc]?.map r.instruction := by
  have slots := congrArg types f.decl
  simp only [original] at slots
  rw [CheckedProc.code,f.graph]
  obtain ⟨r,typed,actual⟩ := SSA.build_typed_reads _ _ _ _ pc
  refine ⟨r,?_,actual⟩
  constructor
  · intro i; simpa only [typeAt,slots] using typed.places i
  · intro i; simpa only [typeAt,slots] using typed.words i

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
