-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs
import Vive.Core.Reference.FrameOccupancy.Ready.Words

/-! Products and variants require every moved field to be live. Projection follows the declared path. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def ProductOperands (rs : List Record) (a : Facts) : Op → Prop
  | .move i _ | .drop i => a[i]!.present = some true
  | .pack _ ids | .inject _ _ ids => ∀ i ∈ ids, a[i]!.present = some true
  | .unpack i _ => (a[i]!.kind matches some (.product _))
  | .caseOf i _ _ borrowed => StorageOperand rs a i (.variant borrowed)
  | .borrow _ i path => (selected rs a[i]! path).isSome
  | .borrowCell _ i x => StorageOperand rs a i .cell ∧ WordOperand a x
  | _ => False

instance (rs a op) : Decidable (ProductOperands rs a op) := by
  cases op <;> unfold ProductOperands <;> infer_instance

theorem Matches.runsProduct (seen : Matches rs args a s) (ok : ProductOperands rs a op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case move | drop =>
    obtain ⟨_, v⟩ := seen.live ok
    simp [runOp, v, bind, Except.bind, pure, Except.pure]
  case pack | inject =>
    have each i h := seen.live (ok i h)
    obtain ⟨_, all⟩ := readList each
    simp [runOp, all, bind, Except.bind, pure, Except.pure]
  case unpack i _ =>
    simp only [ProductOperands] at ok
    split at ok <;> try contradiction
    rename_i ts found
    obtain ⟨_, v, shape⟩ := seen.operand (.inr found)
    cases shape
    simp [runOp, v, bind, Except.bind, pure, Except.pure]
  case caseOf =>
    obtain ⟨_, _, variant⟩ := seen.variant ok
    simp only [runOp, variant, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case borrow =>
    obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨_, v, _⟩ := seen.projects selected
    simp [runOp, v, bind, Except.bind, pure, Except.pure]
  case borrowCell =>
    obtain ⟨b, _, _, valid, shape, v⟩ := seen.storage ok.1
    obtain ⟨_, x⟩ := seen.word ok.2
    cases b <;> cases shape <;> try contradiction
    all_goals
      simp only [runOp, v, x, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      split <;> exact ⟨_, rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
