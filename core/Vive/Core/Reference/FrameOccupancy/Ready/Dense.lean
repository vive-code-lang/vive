-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs

/-! Owner requests and accesses to dense storage take an ordinary outcome from a typed frame. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def DenseOperands (rs : List Record) (a : Facts) : Op → Prop
  | .load _ i n => StorageOperand rs a i .words ∧ WordOperand a n
  | .openSpan _ i n count => StorageOperand rs a i .words ∧ WordOperand a n ∧ WordOperand a count
  | .store i n v => a[i]!.fits .owner ∧ WordOperand a n ∧ WordOperand a v
  | .cellNew _ x => a[x]!.present = some true
  | .cellTake i _ => (a[i]!.kind matches some (.cell _))
  | .reserve i n => StorageOperand rs a i .reserve ∧ WordOperand a n
  | .shrinkTo i n => StorageOperand rs a i .buffer ∧ WordOperand a n
  | .len _ i => StorageOperand rs a i .length
  | .cellStorage _ i _ | .capacity _ i | .take i _ => StorageOperand rs a i .buffer
  | .put i x => StorageOperand rs a i .buffer ∧ a[x]!.present = some true
  | .exchange i n x => StorageOperand rs a i .exchange ∧ WordOperand a n ∧ a[x]!.present = some true
  | .swap i x y | .reverseRange i x y | .extendWithin i x y =>
      StorageOperand rs a i .buffer ∧ WordOperand a x ∧ WordOperand a y
  | .copyWithin i x y z => StorageOperand rs a i .buffer ∧ WordOperand a x ∧ WordOperand a y ∧ WordOperand a z
  | .releaseEmpty i => StorageOperand rs a i .release
  | _ => False

private theorem reserve (held : liveAt slots i = .ok value) (growth : value.growth = some (old, grow))
    (count : readArg slots n = .ok size) :
    ∃ out, runOp policy slots m (.reserve i n) = .ok out := by
  simp only [runOp, held, growth, count, Result.ok_bind]
  split
  · exact ⟨_, rfl⟩
  cases Reference.request policy m (size.toNat - old) with
  | mk allowed m => cases allowed <;> exact ⟨_, rfl⟩

theorem Matches.runsDense (seen : Matches rs args a s) (ok : DenseOperands rs a op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case' load =>
    obtain ⟨_, words⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2
  case' openSpan =>
    obtain ⟨_, words⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
  case' store =>
    obtain ⟨_, owner, shape⟩ := seen.operand ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
    cases shape
  case cellNew =>
    obtain ⟨_, value⟩ := seen.live ok
    simp only [runOp, value, Result.ok_bind]
    cases Reference.request policy m 1 with
    | mk allowed m => cases allowed <;> exact ⟨_, rfl⟩
  case' cellTake i _ =>
    simp only [runOp, readBuffer]
    simp only [DenseOperands] at ok
    split at ok <;> try contradiction
    rename_i t found
    obtain ⟨_, value, shape⟩ := seen.operand (.inr found)
    cases shape
  case reserve =>
    obtain ⟨_, n⟩ := seen.word ok.2
    obtain ⟨b, _, _, valid, shape, value⟩ := seen.storage ok.1
    cases b <;> cases shape <;> try contradiction
    all_goals exact reserve value rfl n
  case shrinkTo =>
    obtain ⟨old, cells, state⟩ := seen.observe ok.1
    obtain ⟨size, target⟩ := seen.word ok.2
    simp only [runOp, state, target, Result.ok_bind]
    split
    · exact ⟨_, rfl⟩
    cases Reference.request policy m (max cells.size size.toNat) with
    | mk allowed m => cases allowed <;> exact ⟨_, rfl⟩
  case' len =>
    obtain ⟨_, size⟩ := seen.observe ok
  case' cellStorage | take | capacity =>
    obtain ⟨_, _, state⟩ := seen.observe ok
  case' put =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, item⟩ := seen.live ok.2
  case' exchange =>
    simp only [runOp, readBuffer]
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, item⟩ := seen.live ok.2.2
    obtain ⟨b, _, _, valid, shape, state⟩ := seen.storage ok.1
    cases b <;> cases shape <;> try contradiction
  case' swap | reverseRange | extendWithin =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2
  case' copyWithin =>
    obtain ⟨_, _, state⟩ := seen.observe ok.1
    obtain ⟨_, x⟩ := seen.word ok.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.1
    obtain ⟨_, z⟩ := seen.word ok.2.2.2
  case' releaseEmpty =>
    obtain ⟨b, _, _, valid, shape, state⟩ := seen.storage ok
    cases b <;> cases shape <;> try contradiction
  all_goals
    simp only [runOp, projectWindow, Result.pure_ok, Result.ok_bind, Bool.false_eq_true, ↓reduceIte, *]
    repeat' first | exact ⟨_, rfl⟩ | split

end Vive.Core.Reference.FrameOccupancy.Composition
