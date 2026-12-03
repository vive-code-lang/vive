-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Steps

/-! Jump chains in the Reference machine. A jump changes only the program
    counter. Two finite skips reaching actions from the same counter must
    reach the same action, even in a procedure with jump cycles. -/

namespace ViveProofs.Divergence
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine
open Vive.Compiler.Correspondence.Alignment

def Action (a : CheckedProc) (i : Nat) := ∀ dst, a.code[i]? ≠ some (.jump dst)

theorem siteSkip (s : Site p q names a b i j) (n : Nat) :
    Site p q names a b (skip a n i) j := by
  induction n generalizing i with
  | zero => exact s
  | succ n ih =>
    rw [skip]
    split
    · exact ih (s.jump (by assumption))
    · exact s

/-- At an action the validator has checked the corresponding instruction
    after skipping the target's leading jumps. -/
theorem actionTarget (s : Site p q names a b i j) (h : Action a i) :
    Action b (head b j) := by
  intro dst jump
  obtain ⟨_,_,target⟩ := Surface.actions s h
  simp [jump,Surface.action] at target

private theorem skipAdd (a : CheckedProc) (n k i : Nat) :
    skip a (n + k) i = skip a k (skip a n i) := by
  induction n generalizing i with
  | zero => simp [skip]
  | succ n ih =>
    simp only [Nat.succ_add, skip]
    split
    · exact ih _
    · cases k <;> simp_all [skip]

private theorem skipAction (h : Action a i) (k : Nat) : skip a k i = i := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [skip]
    split
    · exact (h _ (by assumption)).elim
    · rfl

theorem skipActionEq (h : Action a (skip a n i)) (g : Action a (skip a k i)) :
    skip a n i = skip a k i := by
  calc
    skip a n i = skip a (n + k) i := by rw [skipAdd, skipAction h]
    _ = skip a k i := by rw [Nat.add_comm, skipAdd, skipAction g]

theorem skipJump {a : CheckedProc} (h : a.code[skip a n i]? = some (.jump dst)) :
    skip a (n + 1) i = dst := by
  rw [skipAdd, skip, h]
  rfl

/-- When the two procedures validate in both directions, every finite jump
    chain reaching an action ends at the head used by the validator. -/
theorem actionHere (here : Site p q names a b i j) (there : Site q p back b a j i)
    (ran : Action a (skip a n i)) : skip a n i = head a i := by
  apply skipActionEq ran
  exact actionTarget (siteSkip there b.code.size) (actionTarget (siteSkip here n) ran)

end ViveProofs.Divergence
