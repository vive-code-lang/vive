-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Bound

/-! A scheduler can repeatedly select one waiting child. A sufficient
    fairness condition is that every suffix of its tick stream covers
    every residue at the depth of the current tree. -/
namespace Vive.Core.Reference.Interleaving.Waiting
open Scheduler (Task World)
open Authority (Ready Plan selected)

/-- Include every possible set of low bits in every suffix. -/
def Recurrent (turn : Nat → Nat) :=
  ∀ depth start target : Nat, ∃ k : Nat, turn (start+k) % 2^depth = target % 2^depth

theorem ascending : Recurrent (fun i => i) := by
  intro n start target
  have plenty : start ≤ 2^n * start := by
    have pos : 1 ≤ 2^n := Nat.pow_pos (by decide)
    simpa using Nat.mul_le_mul_right start pos
  refine ⟨target + 2^n * start - start,?_⟩
  rw [show start + (target + 2^n * start - start) = target + 2^n * start by omega]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem multiples (t : Task) (a n : Nat) :
    selected cfg (a + 2^depth t * n) t = selected cfg a t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,selected_period,ih]

private theorem modulo (t : Task) (a : Nat) : selected cfg (a % 2^depth t) t = selected cfg a t := by
  have eq := multiples (cfg := cfg) t (a % 2^depth t) (a / 2^depth t)
  rw [Nat.mod_add_div] at eq
  exact eq.symm

theorem same_turn (t : Task) (equal : i % 2^depth t = j % 2^depth t) : selected cfg i t = selected cfg j t :=
  (modulo t i).symm.trans (equal ▸ modulo t j)

variable {p : Checked} {plan : Plan p} {w : World} {id : Nat}

theorem Recurrent.serves (fair : Recurrent turn) (ready : Ready plan id w.protocols d q t)
    (open_ : ¬ Deadlocked cfg w.protocols t) (start : Nat) :
    ∃ k, Schedule.run p cfg policy t w ((List.range' start k).map turn) = .ok (t,w) ∧
      blocked cfg w.protocols t (turn (start+k)) = false := by
  have exists_ : ∃ tick, blocked cfg w.protocols t tick = false := by
    apply Classical.byContradiction
    intro none_
    exact open_ fun tick => by
      cases h : blocked cfg w.protocols t tick
      · exact (none_ ⟨_,h⟩).elim
      · rfl
  obtain ⟨tick,enabled⟩ := exists_
  obtain ⟨n,residue⟩ := fair (depth t) start tick
  have next : blocked cfg w.protocols t (turn (start+n)) = false := by
    unfold blocked
    rw [same_turn t residue]
    exact enabled
  obtain ⟨k,_,result⟩ := first (policy := policy) turn ready next
  exact ⟨k,result⟩

/-- If a particular choice blocks, a schedule can spend arbitrarily
    many ticks on it regardless of what its siblings could do. -/
theorem repeated_wait (ready : Ready plan id w.protocols d q t) (wait : blocked cfg w.protocols t tick) (n : Nat) :
    Schedule.run p cfg policy t w (List.replicate n tick) = .ok (t,w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Schedule.run,blocked_step ready wait]; exact ih

end Vive.Core.Reference.Interleaving.Waiting
