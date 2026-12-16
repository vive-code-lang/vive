-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs

/-! Opening a slice or traversing a compaction cursor either produces its result or takes its refusal edge. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def SequenceOperands (rs : List Record) (a : Facts) : Op → Prop
  | .openSlice _ i x y => StorageOperand rs a i .window ∧ WordOperand a x ∧ WordOperand a y
  | .fillRange i first stop seed =>
      StorageOperand rs a i .buffer ∧ WordOperand a (first.getD (.lit 0)) ∧
        WordOperand a stop ∧ a[seed]!.present = some true
  | .copyFromSlice i x y src =>
      StorageOperand rs a i .buffer ∧ StorageOperand rs a src .slice ∧ WordOperand a x ∧ WordOperand a y
  | .appendSlice i src => StorageOperand rs a i .buffer ∧ StorageOperand rs a src .slice
  | .compactOpen _ i x => StorageOperand rs a i .buffer ∧ WordOperand a x
  | .compactKeep i x => StorageOperand rs a i .cursor ∧ a[x]!.present = some true
  | .compactClose _ i | .compactNext i _ | .compactNextBack i _ => StorageOperand rs a i .cursor
  | .compactLast _ i => a[i]!.cursor?.isSome
  | _ => False

theorem Matches.runsSequence (seen : Matches rs args row s) (ok : SequenceOperands rs row op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case' openSlice =>
    obtain ⟨b, _, _, valid, shape, v⟩ := seen.storage ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
    cases b <;> cases shape <;> try contradiction
  case' fillRange _ first _ _ =>
    obtain ⟨_, _, buf⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.1
    obtain ⟨_, seed⟩ := seen.live ok.2.2.2
    cases first <;> simp only [Option.getD] at x
  case' copyFromSlice =>
    obtain ⟨_, _, buf⟩ := seen.observe ok.1
    obtain ⟨_, view⟩ := seen.observe ok.2.1
    obtain ⟨_, x⟩ := seen.word ok.2.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.2
  case' appendSlice =>
    obtain ⟨_, _, buf⟩ := seen.observe ok.1
    obtain ⟨_, view⟩ := seen.observe ok.2
  case' compactOpen =>
    obtain ⟨_, _, buf⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2
  case' compactKeep =>
    obtain ⟨_, _, cursor⟩ := seen.observe ok.1
    obtain ⟨_, item⟩ := seen.live ok.2
  case' compactClose | compactNext | compactNextBack =>
    obtain ⟨_, _, cursor⟩ := seen.observe ok
  case' compactLast =>
    obtain ⟨_, _, cursor, _⟩ := seen.sharedCursor (Option.isSome_iff_exists.mp ok).choose_spec
  all_goals
    simp only [runOp, Option.mapM, projectWindow, Value.elements, Value.liveCells?, Result.pure_ok, Result.ok_bind,
      Bool.false_eq_true, ↓reduceIte, *]
    repeat' first | exact ⟨_, rfl⟩ | split

end Vive.Core.Reference.FrameOccupancy.Composition
