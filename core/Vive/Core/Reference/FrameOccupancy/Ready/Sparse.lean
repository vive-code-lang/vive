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

theorem Matches.runsSparse (seen : Matches rs args a s) (ok : SparseOperands rs a op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case' scap | slen =>
    obtain ⟨_, _, state⟩ := seen.observe ok
  case' smask | shas | stake =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2
  case' sfind =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
  case' sput | exchangeField =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, item⟩ := seen.live ok.2.2
  case' srotate | smoveWithin =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.1
    obtain ⟨_, z⟩ := seen.word ok.2.2.2
  case' smove =>
    obtain ⟨_, _, src⟩ := seen.observe ok.1
    obtain ⟨_, _, dst⟩ := seen.observe ok.2.1
    obtain ⟨_, x⟩ := seen.word ok.2.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.2
  all_goals
    simp only [runOp, Result.pure_ok, Result.ok_bind, *]
    repeat' first | exact ⟨_, rfl⟩ | split

end Vive.Core.Reference.FrameOccupancy.Composition
