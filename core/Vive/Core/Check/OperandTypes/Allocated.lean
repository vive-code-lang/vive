-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Deferred
import Vive.Core.Typing.Allocation.Operands

/-! The physical naming stage preserves the source operand evidence
    even on instructions excluded from the flow traversal. -/
namespace Vive.Core.Check.OperandScope
variable {g : Typing.Env} {r : ReadMap}

private theorem Within.remap (ty : r.Typed g.slots) (w : Within g.slots.size arg) : Within g.slots.size (r.argument arg) := by
  cases arg
  · trivial
  exact (ty.words.width _).mpr w

private theorem same (ids : List Nat) : r.operation (.endLoans ids) = .endLoans ids := by
  simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,ReadMap.operand,Id.run,List.mapM_id]
  exact List.map_id _

theorem Deferred.remap (ty : r.Typed g.slots) (h : Deferred g op) : Deferred g (r.operation op) := by
  cases op <;> try contradiction
  case endLoans ids => rw [same]; exact h
  case bank b =>
    cases b <;> try exact h
    case save => exact ⟨h.1,Within.remap ty h.2⟩
    case copy =>
      obtain ⟨d,a,i,j,n⟩ := h
      exact ⟨d,(ty.places.width _).mpr a,Within.remap ty i,Within.remap ty j,Within.remap ty n⟩
  case protocol op =>
    cases op <;> try exact h
    exact (ty.places.width _).mpr h

theorem Resolved.remap (h : Resolved g op) (ty : r.Typed g.slots) : Resolved g (r.operation op) :=
  h.imp (fun known => known.remap ty) (Deferred.remap ty)

end Vive.Core.Check.OperandScope
