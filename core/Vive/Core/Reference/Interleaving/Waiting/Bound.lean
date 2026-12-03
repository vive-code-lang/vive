-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Turns
import Vive.Core.Reference.Interleaving.Runnable.Prefix

/-! The low bit of a tick selects a child, and the remaining bits
    select through nested joins. During consecutive waits the tree is
    fixed. One full period therefore decides whether it is deadlocked. -/
namespace Vive.Core.Reference.Interleaving.Waiting
open Scheduler (Task World)
open Authority (Store Action Ready Plan selected)

def depth : Task → Nat
  | .active _ | .returned .. => 0
  | .joining _ _ _ l r => max (depth l) (depth r) + 1

variable {p : Checked} {plan : Plan p} {id : Nat} {w : World}

private theorem period (enough : depth t ≤ n) (tick : Nat) :
    selected cfg (tick+2^n) t = selected cfg tick t := by
  induction t generalizing tick n with
  | active | returned => rfl
  | joining a site cut l r il ir =>
    cases n with
    | zero => simp [depth] at enough
    | succ n =>
      have dl : depth l ≤ n := by simp only [depth] at enough; omega
      have dr : depth r ≤ n := by simp only [depth] at enough; omega
      have parity : (tick+2^(n+1)) % 2 = tick % 2 := by rw [Nat.pow_succ]; omega
      have next : (tick+2^(n+1)) / 2 = tick / 2 + 2^n := by rw [Nat.pow_succ]; omega
      rw [Authority.selected.eq_def,Authority.selected.eq_def]
      dsimp only
      simp only [parity,next,il dl,ir dr]

theorem selected_period (t : Task) (tick : Nat) : selected cfg (tick+2^depth t) t = selected cfg tick t :=
  period (Nat.le_refl _) tick

private theorem window {P : Nat → Prop} (pos : 0 < n) (shift : ∀ t, P (t+n) ↔ P t)
    (all : ∀ i, i < n → P (start+i)) : ∀ t, P t := by
  induction start with
  | zero =>
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t < n
      · simpa using all t small
      · have prev := (shift (t-n)).mpr (ih (t-n) (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at prev
  | succ start ih =>
    apply ih
    intro i small
    cases i with
    | zero =>
      apply (shift start).mp
      rw [show start+n = start+1+(n-1) by omega]
      exact all _ (by omega)
    | succ i =>
      rw [show start+(i+1) = start+1+i by omega]
      exact all i (by omega)

theorem deadlocked_iff (start : Nat) :
    Deadlocked cfg g t ↔ ∀ i, i < 2^depth t → blocked cfg g t (start+i) := by
  constructor
  · exact fun dead i _ => dead (start+i)
  · intro all
    refine window (n := 2^depth t) (by exact Nat.pow_pos (by decide)) ?_ all
    intro i
    unfold blocked
    rw [selected_period]

theorem first (turn : Nat → Nat) (ready : Ready plan id w.protocols d q t)
    (go : blocked cfg w.protocols t (turn (start+n)) = false) :
    ∃ k ≤ n, Schedule.run p cfg policy t w ((List.range' start k).map turn) = .ok (t,w) ∧
      blocked cfg w.protocols t (turn (start+k)) = false := by
  induction n generalizing start with
  | zero => exact ⟨0,by omega,rfl,go⟩
  | succ n ih =>
    cases wait : blocked cfg w.protocols t (turn start) with
    | false => exact ⟨0,by omega,rfl,wait⟩
    | true =>
      rw [show start+(n+1) = start+1+n by omega] at go
      obtain ⟨k,small,steps,now⟩ := ih go
      refine ⟨k+1,by omega,?_,?_⟩
      · rw [List.range'_succ,List.map_cons,Schedule.run,blocked_step ready wait]
        exact steps
      · rwa [show start+(k+1) = start+1+k by omega]

/-- From any offset, the executable scheduler encounters a nonwaiting
    transition within one period, unless every worker selection blocks.
    The preceding ticks leave the complete task and store intact. -/
theorem enabled_within (ready : Ready plan id w.protocols d q t)
    (runs : Runnable.Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (enabled : ¬ Deadlocked cfg w.protocols t) (start : Nat) :
    ∃ k, k < 2^depth t ∧ Schedule.run p cfg policy t w (List.range' start k) = .ok (t,w) ∧
      blocked cfg w.protocols t (start+k) = false ∧ ∃ u v, Scheduler.step p cfg policy (start+k) w t = .ok (u,v) := by
  have skip : ∃ i, i < 2^depth t ∧ blocked cfg w.protocols t (start+i) = false := by
    apply Classical.byContradiction
    intro h
    exact enabled ((deadlocked_iff start).mpr fun i small => by
      cases eq : blocked cfg w.protocols t (start+i)
      · exact (h ⟨i,small,eq⟩).elim
      · rfl)
  obtain ⟨i,short,command⟩ := skip
  obtain ⟨k,limited,earlier,go⟩ := first (policy := policy) (fun i => i) ready command
  obtain ⟨u,v,ran,_⟩ := runs.next (start+k)
  exact ⟨k,by omega,by simpa using earlier,go,u,v,ran⟩

end Vive.Core.Reference.Interleaving.Waiting
