-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs

/-! Scalar operations can refuse on value checks. Reading their operands succeeds once each slot has the expected representation. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def IntegerOperand (row : Facts) : Arg → Prop
  | .lit _ => True
  | .reg i => row[i]!.fits .word ∨ row[i]!.fits .octet

instance (row x) : Decidable (IntegerOperand row x) := by
  cases x <;> unfold IntegerOperand <;> infer_instance

theorem Matches.integer (seen : Matches rs args row s) (valid : IntegerOperand row x) :
    ∃ n, readInteger s x = .ok n := by
  cases x with
  | lit n => exact ⟨n, rfl⟩
  | reg i =>
    rcases valid with ok | ok
    all_goals
      obtain ⟨_, read, typed⟩ := seen.operand ok
      cases typed
      simp [readInteger, read, bind, Except.bind, pure, Except.pure]

theorem Matches.float (seen : Matches rs args row s) (valid : row[i]!.fits (.fp p)) :
    ∃ bits, readFloat s p i = .ok bits := by
  obtain ⟨_, read, typed⟩ := seen.operand valid
  cases typed
  simp [readFloat, read, bind, Except.bind, pure, Except.pure]

def ScalarInputs (rs : List Record) (a : Facts) : ScalarInstr → Prop
  | .integer _ x y => IntegerOperand a x ∧ IntegerOperand a y
  | .copy i => a[i]!.present = some true
  | .tag i b => StorageOperand rs a i (.variant b)
  | .project i path => (selected rs a[i]! path).isSome
  | .boolSet _ => True
  | .boolXor i j => WordOperand a (.reg i) ∧ WordOperand a (.reg j)
  | .wordOfBool i => WordOperand a (.reg i)
  | .octetOfWord x | .fromBits _ x => WordOperand a x
  | .ofInt _ _ x => IntegerOperand a x
  | .wordOfOctet i => a[i]!.fits .octet
  | .bits p i | .toInt p _ i | .neg p i | .sqrt p i | .convert p _ i => a[i]!.fits (.fp p)
  | .binary p _ i j => a[i]!.fits (.fp p) ∧ a[j]!.fits (.fp p)
  | .fma p i j k => a[i]!.fits (.fp p) ∧ a[j]!.fits (.fp p) ∧ a[k]!.fits (.fp p)

instance (rs a op) : Decidable (ScalarInputs rs a op) := by
  cases op <;> unfold ScalarInputs <;> infer_instance

theorem Matches.scalarResult (seen : Matches rs args a s) (ok : ScalarInputs rs a op) :
    ∃ v, Reference.scalarResult s op = .ok v := by
  cases op <;> simp only [ScalarInputs] at ok
  case boolSet => exact ⟨_, rfl⟩
  case copy =>
    obtain ⟨_, x⟩ := seen.live ok
    simp [Reference.scalarResult, x, bind, Except.bind, pure, Except.pure]
  case tag =>
    obtain ⟨_,_,read⟩ := seen.variant ok
    simp [Reference.scalarResult, read, bind, Except.bind, pure, Except.pure]
  case project =>
    obtain ⟨_, k⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨_, x, _⟩ := seen.projects k
    simp [Reference.scalarResult, x, bind, Except.bind, pure, Except.pure]
  case integer =>
    obtain ⟨_, x⟩ := seen.integer ok.1
    obtain ⟨_, y⟩ := seen.integer ok.2
    simp [Reference.scalarResult, x, y, bind, Except.bind, pure, Except.pure]
  case boolXor =>
    obtain ⟨_, x⟩ := seen.word ok.1
    obtain ⟨_, y⟩ := seen.word ok.2
    simp [Reference.scalarResult, x, y, bind, Except.bind, pure, Except.pure]
  case ofInt =>
    obtain ⟨_, x⟩ := seen.integer ok
    simp [Reference.scalarResult, x, bind, Except.bind, pure, Except.pure]
  case wordOfBool | octetOfWord | fromBits =>
    obtain ⟨_, x⟩ := seen.word ok
    simp only [Reference.scalarResult, x, bind, Except.bind, pure, Except.pure]
    first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩
  case wordOfOctet =>
    obtain ⟨_, x, typed⟩ := seen.operand ok
    cases typed
    simp [Reference.scalarResult, x, bind, Except.bind, pure, Except.pure]
  case neg | sqrt | bits | convert | toInt =>
    obtain ⟨_, x⟩ := seen.float ok
    simp [Reference.scalarResult, x, bind, Except.bind, pure, Except.pure]
  case binary =>
    obtain ⟨_, x⟩ := seen.float ok.1
    obtain ⟨_, y⟩ := seen.float ok.2
    simp [Reference.scalarResult, x, y, bind, Except.bind, pure, Except.pure]
  case fma =>
    obtain ⟨_, x⟩ := seen.float ok.1
    obtain ⟨_, y⟩ := seen.float ok.2.1
    obtain ⟨_, z⟩ := seen.float ok.2.2
    simp [Reference.scalarResult, x, y, z, bind, Except.bind, pure, Except.pure]

theorem Matches.runsScalar (seen : Matches rs args row s) (ok : ScalarInputs rs row expr) :
    ∃ out, runOp policy s m (.scalar i expr) = .ok out := by
  obtain ⟨_, read⟩ := seen.scalarResult ok
  simp only [runOp, read, bind, Except.bind]
  split <;> exact ⟨_, rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
