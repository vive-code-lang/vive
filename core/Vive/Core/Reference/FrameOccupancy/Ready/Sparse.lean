-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs

/-! Indexed operations inspect occupancy before accessing or relocating an element. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def SparseOperands (rs : List Record) (a : Facts) : Op → Prop
  | .scap _ i | .slen _ i => StorageOperand rs a i .indexed
  | .smask _ i x | .shas i x | .stake i x _ => StorageOperand rs a i .indexed ∧ WordOperand a x
  | .sfind _ i x y => StorageOperand rs a i .indexed ∧ WordOperand a x ∧ WordOperand a y
  | .sput i x e | .exchangeField i x _ e => StorageOperand rs a i .indexed ∧ WordOperand a x ∧ a[e]!.present = some true
  | .srotate i x y z | .smoveWithin i x y z =>
      StorageOperand rs a i .indexed ∧ WordOperand a x ∧ WordOperand a y ∧ WordOperand a z
  | .smove i x j y =>
      StorageOperand rs a i .indexed ∧ StorageOperand rs a j .indexed ∧ WordOperand a x ∧ WordOperand a y
  | _ => False

instance (rs a op) : Decidable (SparseOperands rs a op) := by
  cases op <;> unfold SparseOperands <;> infer_instance

theorem Matches.runsSparse (seen : Matches rs args a s) (ok : SparseOperands rs a op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case scap | slen =>
    obtain ⟨_, _, state⟩ := seen.indexed ok
    simp [runOp, state, bind, Except.bind, pure, Except.pure]
  case smask | shas | stake =>
    obtain ⟨_, _, state⟩ := seen.indexed ok.1
    obtain ⟨_, x⟩ := seen.word ok.2
    simp only [runOp, state, x, bind, Except.bind]
    first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩
  case sfind =>
    obtain ⟨_, _, state⟩ := seen.indexed ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
    simp [runOp, state, x, y, bind, Except.bind, pure, Except.pure]
  case sput | exchangeField =>
    obtain ⟨_, _, state⟩ := seen.indexed ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, item⟩ := seen.live ok.2.2
    simp only [runOp, state, x, item, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case srotate | smoveWithin =>
    obtain ⟨_, _, state⟩ := seen.indexed ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.1
    obtain ⟨_, z⟩ := seen.word ok.2.2.2
    simp only [runOp, state, x, y, z, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case smove =>
    obtain ⟨_, _, src⟩ := seen.indexed ok.1
    obtain ⟨_, _, dst⟩ := seen.indexed ok.2.1
    obtain ⟨_, x⟩ := seen.word ok.2.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.2
    simp only [runOp, src, dst, x, y, bind, Except.bind, pure, Except.pure]
    repeat' first | split | exact ⟨_, rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
