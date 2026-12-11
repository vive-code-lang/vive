-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Opcode
import Vive.Core.IR.Lanes

/-!
# Packed operation admission

Core names a packed primitive by its full spelling, places the
destination first and requires an explicit width at the end of its
operand list. Unary forms have a zero second operand in the graph.
-/

namespace ViveProofs.Arithmetic.Packed
open Vive.Core Vive.Core.IR

theorem width_iff (s : String) (w : LaneWidth) :
    LaneWidth.parse? s = some w ↔ s = toString w.bits := by
  constructor
  · unfold LaneWidth.parse?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases w <;> rfl

theorem bits_iff (n : Nat) (w : LaneWidth) :
    LaneWidth.ofBits? n = some w ↔ n = w.bits := by
  constructor
  · unfold LaneWidth.ofBits?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases w <;> rfl

/-- The exact list of operands for a specified pair and width. -/
def Shape (op : LaneOp) (args : List α) (zero width a b : α) : Prop :=
  if op.unary then args = [a, width] ∧ b = zero else args = [a, b, width]

theorem arguments_iff (op : LaneOp) (args : List α) (zero : α) (readWidth : α → Option LaneWidth)
    (width : LaneWidth) (a b : α) :
    op.arguments args zero readWidth = .ok ⟨width, a, b⟩ ↔
      ∃ bits, readWidth bits = some width ∧ Shape op args zero bits a b := by
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;>
    cases unary : op.unary <;>
    simp [LaneOp.arguments, Shape, unary, throw, bind, Except.bind, pure, Except.pure]
  · cases h : readWidth y <;> simp [h, eq_comm, and_comm, and_assoc]
  · cases h : readWidth z <;> simp [h, eq_comm, and_comm, and_assoc]

private theorem resolve_eq (p : Program) (d : Check.OperandScope) (target : String) (op : LaneOp)
    (args : List String) :
    Check.resolveOp p d (op.spelling :: target :: args) = Check.resolveLane d target op args := by
  have known := (op.parse?_iff op.spelling).mpr rfl
  have group : Vive.Source.StorageOp.group? op.spelling = some .lane := by cases op <;> rfl
  simp only [Check.resolveOp, List.headD_cons, group, known]

/-- Resolving a packed instruction succeeds exactly when the argument
    shape and all typed operand lookups agree. This identifies the
    opcode, width and positions in the resulting Core instruction. -/
theorem resolve_iff (p : Program) (scope : Check.OperandScope) (target : String)
    (op : LaneOp) (args : List String) (actual : Op) :
    Check.resolveOp p scope (op.spelling :: target :: args) = .ok actual ↔
      ∃ width a b dst x y,
        Shape op args "0" (toString width.bits) a b ∧
        scope.typed target .word = .ok dst ∧ scope.word a = .ok x ∧ scope.word b = .ok y ∧
        actual = .bin (.lanes op width) dst x y := by
  rw [resolve_eq]
  unfold Check.resolveLane
  constructor
  · intro result
    obtain ⟨⟨width,a,b⟩, call, result⟩ := Result.bind_ok result
    obtain ⟨bits, words, shape⟩ := (arguments_iff ..).mp call
    rw [(width_iff ..).mp words] at shape
    obtain ⟨dst, target, result⟩ := Result.bind_ok result
    obtain ⟨x, left, result⟩ := Result.bind_ok result
    obtain ⟨y, right, result⟩ := Result.bind_ok result
    exact ⟨width, a, b, dst, x, y, shape, target, left, right, (Except.ok.inj result).symm⟩
  · rintro ⟨width, a, b, dst, x, y, shape, dest, left, right, rfl⟩
    have call := (arguments_iff op args "0" LaneWidth.parse? width a b).mpr
      ⟨toString width.bits, (width_iff ..).mpr rfl, shape⟩
    simp [call, dest, left, right, bind, Except.bind, pure, Except.pure]

end ViveProofs.Arithmetic.Packed
