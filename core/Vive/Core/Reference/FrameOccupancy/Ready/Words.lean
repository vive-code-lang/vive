-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Operands
import Vive.Core.Reference.Primitive.Words

/-! Word operands are immediate values or occupied slots holding words.
    Allocation refusal and arithmetic refusal are ordinary outcomes. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

open scoped Vive.Core.Result

def WordOperands (row : Facts) : Op → Prop
  | .joinStart | .clear .. | .endLoans .. => True
  | .alloc _ a | .init _ a | .sinit _ a => WordOperand row a
  | .fromWords _ xs => ∀ x ∈ xs, WordOperand row x
  | op => WordInputs (WordOperand row) op

private theorem Matches.arithmetic (seen : Matches rs args row s) (ok : WordInputs (WordOperand row) op) :
    ∃ out, runOp policy s m op = .ok out := by
  rcases ok.run (put := fun (a : Facts) i => a.set! i (.data .word)) (fun x => seen.word x)
      seen (fun row i _ => row.put i (Fact.stored .word)) with ⟨_,done,_⟩ | done
  all_goals exact ⟨_,done⟩

theorem readList {f : α → Result β} {xs : List α}
    (each : ∀ x ∈ xs, ∃ v, f x = .ok v) : ∃ vs, xs.mapM f = .ok vs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨v, one⟩ := each x (.head _)
    obtain ⟨vs, all⟩ := ih (fun y h => each y (.tail _ h))
    exact ⟨v :: vs, by simp [List.mapM_cons, one, all]⟩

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
  | mk allowed m => cases allowed <;> simp [made]

theorem Matches.runsWords (seen : Matches rs args row s) (ok : WordOperands row op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case joinStart | clear | endLoans => exact ⟨_, rfl⟩
  case set | countZeros | lookup | bin | cmp | boolEq | divmod | select => exact seen.arithmetic ok
  case init | sinit =>
    obtain ⟨n, a⟩ := seen.word ok
    simp only [runOp, a, Result.ok_bind]
    cases Reference.request policy m n.toNat with
    | mk allowed m => cases allowed <;> exact ⟨_, rfl⟩
  case alloc =>
    obtain ⟨_, a⟩ := seen.word ok
    simp only [runOp, a, Result.ok_bind]
    exact newOwner_ready ⟨_, rfl⟩
  case fromWords _ xs =>
    simp only [runOp]
    apply newOwner_ready
    apply readArray
    exact fun x h => seen.word (ok x (by simpa using h))

end Vive.Core.Reference.FrameOccupancy.Composition
