-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes
import Vive.Core.Typing.Traversal

/-! A record or variant transfer uses one distinct home per member.
    These type and index facts apply to lexical and projected slots. -/
namespace Vive.Core.Check.OperandScope
open Typing (Env HasOperands)
open Result

variable {g : Env} {root : Nat} {ids : List Nat}

structure Members (g : Env) (ts : Option (List Ty)) (root : Nat) (ids : List Nat) : Prop where
  distinct : (root :: ids).Nodup
  types : ts = some (ids.map g.ty)
  bounds : ∀ i ∈ root :: ids, i < g.slots.size

private theorem Members.operands (h : Members g ts root ids) (shape : Typing.Shape g op)
    (ports : Typing.operands op = (ids.reverse.map (field,·) ++ [(parent,root)],[])) : HasOperands g op := by
  unfold HasOperands
  rw [ports]
  refine ⟨shape,fun pair hit => ?_,by simp⟩
  rcases List.mem_append.mp hit with member | start
  · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp member
    exact h.bounds i (.tail _ (List.mem_reverse.mp mem))
  cases List.mem_singleton.mp start
  exact h.bounds root List.mem_cons_self

theorem Members.pack (h : Members g (g.fields (g.ty root)) root ids) : HasOperands g (.pack root ids) :=
  h.operands ⟨h.distinct,h.types⟩ Typing.Traversal.packing

theorem Members.unpack (h : Members g (g.fields (g.ty root)) root ids) : HasOperands g (.unpack root ids) :=
  h.operands ⟨h.distinct,h.types⟩ Typing.Traversal.unpacking

theorem Members.inject (h : Members g (g.payload (g.ty root) tag false false) root ids) : HasOperands g (.inject root tag ids) :=
  h.operands ⟨h.distinct,h.types⟩ Typing.Traversal.packing

theorem Members.inspect {loan : Bool} (h : Members g (g.payload (g.ty root) tag true loan) root ids) : HasOperands g (.caseOf root tag ids loan) := by
  apply h.operands (op:=.caseOf root tag ids loan) (field:=.write) (parent:=if loan then .address else .take) ⟨h.distinct,h.types⟩
  simp [Typing.Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Typing.Traversal.recordSlot_run,Typing.Traversal.slots_run]

end Vive.Core.Check.OperandScope
