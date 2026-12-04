-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Arrival

/-! Recover a shorter path to the actual source of a compressed read. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
private theorem unchanged {cfg : CFG} (h : Indexed cfg) (mark : cfg.fixedInputs[i]! = true) :
    cfg.entry[i]! = true ∧ ∀ (pc : Nat) side, Keeps i (changes cfg.effects[pc]! side) := by
  have yes : cfg.fixedInputs[i]? = some true := by
    cases get : cfg.fixedInputs[i]? <;> simp_all [getElem!_def]
  rw [h.fixed,fixed_iff] at yes
  refine ⟨by simp [getElem!_def,yes.1],?_⟩
  intro pc side
  have both : Unwritten i cfg.effects[pc]! := by
    by_cases bound : pc < cfg.effects.size
    · rw [getElem!_pos cfg.effects pc bound]
      exact yes.2 _ (Array.getElem_mem bound)
    rw [getElem!_neg cfg.effects pc bound]
    exact ⟨keeps_nil,keeps_nil⟩
  cases side <;> first | exact both.1 | exact both.2 | exact keeps_nil

theorem Arrived.fixed {path : Routes cfg} (a : Arrived path v n pc i) (h : Indexed cfg) (mark : cfg.fixedInputs[i]! = true) :
    v = .input i := by
  obtain ⟨on,holds⟩ := unchanged h mark
  induction n generalizing pc with
  | zero => cases a
  | succ n ih =>
    cases a with
    | via _ _ sent =>
      cases sent with
      | entry eq => simpa [on] using eq.symm
      | assign w | copy w _ => exact (holds _ _ _ w.1).elim
      | keep _ last_ => exact ih last_

theorem Direct.rewind {path : Routes cfg} (d : Direct cfg.predecessors cfg.effects pc e) (a : Arrived path v n pc i) :
    ∃ m < n, Delivered path v m e i ∧ Relay (On path e i) (At path pc i) := by
  induction d generalizing n with
  | atEdge only_ => exact a.sole only_
  | @skip pc prev e side only_ yes no earlier ih =>
    obtain ⟨k,lt,sent,relay⟩ := a.sole only_
    have clear : Keeps i (changes cfg.effects[prev]! side) := by cases side <;> simp [changes,yes,no]
    obtain ⟨m,small,got,forward⟩ := ih (sent.inherit clear)
    exact ⟨m,by omega,got,(forward.trans (.keep clear)).trans relay⟩

theorem Passage.rewind {path : Routes cfg} (d : Passage cfg i k pc) (a : Arrived path v n pc i) :
    ∃ m ≤ n, Arrived path v m k i ∧ (k ≠ pc → m < n) ∧ Relay (At path k i) (At path pc i) := by
  induction pc generalizing n with
  | zero =>
    have eq : k = 0 := Nat.eq_zero_of_le_zero d.1
    subst k
    exact ⟨_,by omega,a,by simp,.refl⟩
  | succ pc ih =>
    by_cases same : k = pc+1
    · subst k; exact ⟨_,by omega,a,by simp,.refl⟩
    have le : k ≤ pc := by have := d.1; omega
    obtain ⟨one,held⟩ := d.2 pc le (by omega)
    have prior : Passage cfg i k pc := ⟨le,fun l lo hi => d.2 l lo (by omega)⟩
    obtain ⟨l,small,old,send⟩ := a.sole one
    obtain ⟨m,bound,seen,_,relay⟩ := ih prior (old.inherit held)
    exact ⟨m,by omega,seen,by omega,(relay.trans (.keep (side:=.success) held)).trans send⟩

theorem Located.sent {path : Routes cfg} (d : Located cfg pc i (some (k,w))) (a : Arrived path v n pc i) :
    ∃ m < n, Delivered path v m (.from k .success) i ∧ Relay (On path (.from k .success) i) (At path pc i) := by
  obtain ⟨l,le,got,_,relay⟩ := d.2.2.rewind a
  obtain ⟨m,lt,sent,send⟩ := got.sole d.2.1
  exact ⟨m,by omega,sent,send.trans relay⟩

theorem Indexed.origin {path : Routes cfg} (valid : Indexed cfg) (a : Arrived path v n pc i)
    (before : cfg.previous pc i = some (k,d)) : Located cfg pc i (some (k,d)) := by
  rw [←before]
  exact valid.previous pc a.bound i a.width

end ViveProofs.Optimization.Naming
