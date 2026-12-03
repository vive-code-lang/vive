-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! Word operands are immediate values or occupied slots holding words.
    Allocation refusal and arithmetic refusal are ordinary outcomes. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def WordOperands (row : Facts) : Op → Prop
  | .joinStart | .clear .. | .endLoans .. => True
  | .set _ a | .countZeros _ _ a | .alloc _ a | .init _ a | .sinit _ a => WordOperand row a
  | .lookup i _ => WordOperand row (.reg i)
  | .bin _ _ a b | .cmp _ a b | .divmod _ _ a b => WordOperand row a ∧ WordOperand row b
  | .boolEq a b => WordOperand row (.reg a) ∧ WordOperand row (.reg b)
  | .select _ _ a b x y => WordOperand row a ∧ WordOperand row b ∧ WordOperand row x ∧ WordOperand row y
  | .fromWords _ xs => ∀ x ∈ xs, WordOperand row x
  | _ => False

instance (row op) : Decidable (WordOperands row op) := by
  cases op <;> unfold WordOperands <;> infer_instance

theorem readList {f : α → Result β} {xs : List α}
    (each : ∀ x ∈ xs, ∃ v, f x = .ok v) : ∃ vs, xs.mapM f = .ok vs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨v, one⟩ := each x (.head _)
    obtain ⟨vs, all⟩ := ih (fun y h => each y (.tail _ h))
    exact ⟨v :: vs, by simp [List.mapM_cons, one, all, bind, Except.bind, pure, Except.pure]⟩

theorem readArray {f : α → Result β} {xs : Array α}
    (each : ∀ x ∈ xs, ∃ v, f x = .ok v) : ∃ vs, xs.mapM f = .ok vs := by
  obtain ⟨vs, all⟩ := readList (xs := xs.toList) (fun x h => each x (Array.mem_toList_iff.mp h))
  rw [Array.mapM_eq_mapM_toList, all]
  exact ⟨vs.toArray, rfl⟩

private theorem newOwner_ready (init : ∃ cells, build () = .ok cells) :
    ∃ out, newOwner policy s m dst size build = .ok out := by
  obtain ⟨cells, made⟩ := init
  unfold newOwner
  cases Reference.request policy m size with
  | mk allowed m => cases allowed <;> simp [made, bind, Except.bind, pure, Except.pure]

theorem Matches.runsWords (seen : Matches rs args row s) (ok : WordOperands row op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case joinStart | clear | endLoans => exact ⟨_, rfl⟩
  case set | countZeros | lookup =>
    simp only [WordOperands] at ok
    obtain ⟨_, a⟩ := seen.word ok
    simp only [runOp, a, bind, Except.bind]
    first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩
  case bin | cmp | boolEq | divmod =>
    obtain ⟨_, a⟩ := seen.word ok.1
    obtain ⟨_, b⟩ := seen.word ok.2
    simp only [runOp, a, b, bind, Except.bind]
    first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩
  case select fn _ _ _ _ _ =>
    obtain ⟨u, a⟩ := seen.word ok.1
    obtain ⟨v, b⟩ := seen.word ok.2.1
    obtain ⟨_, x⟩ := seen.word ok.2.2.1
    obtain ⟨_, y⟩ := seen.word ok.2.2.2
    simp only [runOp, a, b, bind, Except.bind]
    cases h : fn.eval u v <;> simp [x, y, pure, Except.pure]
  case init | sinit =>
    obtain ⟨n, a⟩ := seen.word ok
    simp only [runOp, a, bind, Except.bind]
    cases Reference.request policy m n.toNat with
    | mk allowed m => cases allowed <;> exact ⟨_, rfl⟩
  case alloc =>
    obtain ⟨_, a⟩ := seen.word ok
    simp only [runOp, a, bind, Except.bind]
    exact newOwner_ready ⟨_, rfl⟩
  case fromWords _ xs =>
    simp only [runOp]
    apply newOwner_ready
    apply readArray
    exact fun x h => seen.word (ok x (by simpa using h))

end Vive.Core.Reference.FrameOccupancy.Composition
