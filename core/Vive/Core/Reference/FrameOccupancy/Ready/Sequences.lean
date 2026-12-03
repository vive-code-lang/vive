-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs

/-! Opening a slice or traversing a compaction cursor either produces its result or takes its refusal edge. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def SequenceOperands (rs : List Record) (a : Facts) : Op → Prop
  | .openSlice _ i x y => StorageOperand rs a i .window ∧ WordOperand a x ∧ WordOperand a y
  | .copyFromSlice i x y src =>
      StorageOperand rs a i .buffer ∧ StorageOperand rs a src .slice ∧ WordOperand a x ∧ WordOperand a y
  | .appendSlice i src => StorageOperand rs a i .buffer ∧ StorageOperand rs a src .slice
  | .compactOpen _ i x => StorageOperand rs a i .buffer ∧ WordOperand a x
  | .compactKeep i x => StorageOperand rs a i .cursor ∧ a[x]!.present = some true
  | .compactClose _ i | .compactNext i _ | .compactNextBack i _ | .compactLast _ i => StorageOperand rs a i .cursor
  | _ => False

instance (rs a op) : Decidable (SequenceOperands rs a op) := by
  cases op <;> unfold SequenceOperands <;> infer_instance

theorem Matches.runsSequence (seen : Matches rs args row s) (ok : SequenceOperands rs row op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case openSlice =>
    obtain ⟨b, _, _, valid, shape, v⟩ := seen.storage ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
    cases b <;> cases shape <;> try contradiction
    all_goals
      simp only [runOp, v, x, y, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
      split <;> exact ⟨_, rfl⟩
  case copyFromSlice =>
    obtain ⟨_, _, buf⟩ := seen.buffer ok.1
    obtain ⟨_, view⟩ := seen.slice ok.2.1
    obtain ⟨_, x⟩ := seen.word ok.2.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.2
    simp only [runOp, buf, view, x, y, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case appendSlice =>
    obtain ⟨_, _, buf⟩ := seen.buffer ok.1
    obtain ⟨_, view⟩ := seen.slice ok.2
    simp only [runOp, buf, view, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case compactOpen =>
    obtain ⟨_, _, buf⟩ := seen.buffer ok.1
    obtain ⟨_, x⟩ := seen.word ok.2
    simp only [runOp, buf, x, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case compactKeep =>
    obtain ⟨_, _, cursor⟩ := seen.cursor ok.1
    obtain ⟨_, item⟩ := seen.live ok.2
    simp only [runOp, cursor, item, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩
  case compactClose | compactNext | compactNextBack | compactLast =>
    obtain ⟨_, _, cursor⟩ := seen.cursor ok
    simp only [runOp, cursor, bind, Except.bind]
    split <;> exact ⟨_, rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
