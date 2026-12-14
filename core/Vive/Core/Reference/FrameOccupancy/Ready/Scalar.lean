-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Bind
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs

/-! Scalar operations can refuse on value checks. Reading their operands succeeds once each slot has the expected representation. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open scoped Vive.Core.Result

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
      simp [readInteger, read]

theorem Matches.float (seen : Matches rs args row s) (valid : row[i]!.fits (.fp p)) :
    ∃ bits, readFloat s p i = .ok bits := by
  obtain ⟨_, read, typed⟩ := seen.operand valid
  cases typed
  simp [readFloat, read]

/-- Arithmetic reads the same carriers in a frame and in a worker. -/
def NumericInputs (word number : Arg → Prop) (octet : Nat → Prop)
    (fp : IEEE.Precision → Nat → Prop) : ScalarInstr → Prop
  | .integer _ x y => number x ∧ number y
  | .boolSet _ => True
  | .boolXor i j => word (.reg i) ∧ word (.reg j)
  | .wordOfBool i => word (.reg i)
  | .octetOfWord x | .fromBits _ x => word x
  | .ofInt _ _ x => number x
  | .wordOfOctet i => octet i
  | .bits p i | .toInt p _ i | .neg p i | .sqrt p i | .convert p _ i => fp p i
  | .binary p _ i j => fp p i ∧ fp p j
  | .fma p i j k => fp p i ∧ fp p j ∧ fp p k
  | _ => False

theorem numericResult (ok : NumericInputs w n b f op)
    (word : ∀ {x}, w x → ∃ v, readArg s x = .ok v)
    (number : ∀ {x}, n x → ∃ v, readInteger s x = .ok v)
    (octet : ∀ {i}, b i → ∃ v, liveAt s i = .ok (.octet v))
    (fp : ∀ {p i}, f p i → ∃ bits, readFloat s p i = .ok bits) :
    ∃ v, Reference.scalarResult s op = .ok v := by
  cases op <;> simp only [NumericInputs] at ok <;> try contradiction
  case boolSet => exact ⟨_, rfl⟩
  case integer =>
    obtain ⟨_, x⟩ := number ok.1
    obtain ⟨_, y⟩ := number ok.2
    simp [Reference.scalarResult, x, y]
  case boolXor =>
    obtain ⟨_, x⟩ := word ok.1
    obtain ⟨_, y⟩ := word ok.2
    simp [Reference.scalarResult, x, y]
  case ofInt =>
    obtain ⟨_, x⟩ := number ok
    simp [Reference.scalarResult, x]
  case wordOfBool | octetOfWord | fromBits =>
    obtain ⟨_, x⟩ := word ok
    simp only [Reference.scalarResult, x, Result.ok_bind, Result.pure_ok]
    first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩
  case wordOfOctet =>
    obtain ⟨_, x⟩ := octet ok
    simp [Reference.scalarResult, x]
  case neg | sqrt | bits | convert | toInt =>
    obtain ⟨_, x⟩ := fp ok
    simp [Reference.scalarResult, x]
  case binary =>
    obtain ⟨_, x⟩ := fp ok.1
    obtain ⟨_, y⟩ := fp ok.2
    simp [Reference.scalarResult, x, y]
  case fma =>
    obtain ⟨_, x⟩ := fp ok.1
    obtain ⟨_, y⟩ := fp ok.2.1
    obtain ⟨_, z⟩ := fp ok.2.2
    simp [Reference.scalarResult, x, y, z]

def ScalarInputs (rs : List Record) (a : Facts) : ScalarInstr → Prop
  | .copy i => a[i]!.present = some true
  | .tag i b => StorageOperand rs a i (.variant b)
  | .project i path => (selected rs a[i]! path).isSome
  | op => NumericInputs (WordOperand a) (IntegerOperand a) (fun i => a[i]!.fits .octet)
      (fun p i => a[i]!.fits (.fp p)) op

instance (rs a op) : Decidable (ScalarInputs rs a op) := by
  cases op <;> simp only [ScalarInputs,NumericInputs] <;> infer_instance

theorem Matches.scalarResult (seen : Matches rs args a s) (ok : ScalarInputs rs a op) :
    ∃ v, Reference.scalarResult s op = .ok v := by
  unfold ScalarInputs at ok
  split at ok
  · obtain ⟨_, x⟩ := seen.live ok
    simp [Reference.scalarResult, x]
  · obtain ⟨_,_,read⟩ := seen.observe ok
    simp [Reference.scalarResult, read]
  · obtain ⟨_, k⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨_, x, _⟩ := seen.projects k
    simp [Reference.scalarResult, x]
  · refine numericResult ok seen.word seen.integer ?_ seen.float
    intro i hit
    obtain ⟨_,read,kind⟩ := seen.operand hit
    cases kind
    exact ⟨_,read⟩

theorem Matches.runsScalar (seen : Matches rs args row s) (ok : ScalarInputs rs row expr) :
    ∃ out, runOp policy s m (.scalar i expr) = .ok out := by
  obtain ⟨_, read⟩ := seen.scalarResult ok
  simp only [runOp, read, Result.ok_bind]
  split <;> exact ⟨_, rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
