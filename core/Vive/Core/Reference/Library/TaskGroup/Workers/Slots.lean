-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Spec
import Vive.Core.Reference.Library.TaskGroup.Clones

/-! The operands for dispatch are the original handles with the
    requested count or either of the computed child counts. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Dialogue (Env)
open Lane (arg)
open SharedCell (handle)

def seed (s : Scope) (pool : Nat) (n : UInt64) : Slots := #[share s,some (.opaque "destinations" pool),key s,word n]

def actual (s : Scope) (pool : Nat) (n : UInt64) : Slots := #[share s,some (Claim.view pool),key s,word n]

def First (s : Scope) (pool : Nat) (n : UInt64) (i : Nat) (e : Env) := e.values i = seed s pool n

def half (n : UInt64) := n >>> 1

theorem split_count (h : 1 < n) :
    0 < (half n).toNat ∧ (half n).toNat < n.toNat ∧
    0 < (n-half n).toNat ∧ (n-half n).toNat < n.toNat ∧ (half n).toNat + (n-half n).toNat = n.toNat := by
  have bound : 1 < n.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h
  have div_ : (half n).toNat = n.toNat/2 := by simp [half,Nat.shiftRight_eq_div_pow]
  have le : half n ≤ n := by simp only [UInt64.le_iff_toNat_le,div_]; omega
  rw [UInt64.toNat_sub_of_le _ _ le,div_]
  omega

variable {s : Scope} {e : Env}

theorem First.bind (h : First s pool n i e) : First s pool n (i+1) (e.bind slots m) := h

private theorem read (h : First s pool n i e) : Lane.scalar e i 3 = n := by
  change (match arg e i 3 with | .word w => w | _ => 0) = _
  simp only [arg,show e.values i = _ from h]; rfl

theorem First.positive (h : First s pool n 0 e) : multiple.holds e = decide (1 < n) := by
  change decide (1 < Lane.scalar e 0 3) = _
  rw [read h]

private theorem all_ (h : First s pool n i e) : some (arg e i 0) = share s ∧
    Value.reference (arg e i 1) = Claim.view pool ∧ some (arg e i 2) = key s := by
  simp only [arg,show e.values i = _ from h]
  exact ⟨rfl,rfl,rfl⟩

theorem First.handles (h : First s pool n i e) : e.slots (Workers.handles i) = s.id.args pool := by
  change #[some (arg e i 0),some (.reference (arg e i 1)),some (arg e i 2)] = _
  obtain ⟨a,b,c⟩ := all_ h
  rw [a,b,c]; rfl

private theorem workers (h : First s pool n i e) {x : Dialogue.Scalar} :
    e.slots (args i (.word (.ref x))) = actual s pool (x.eval e) := by
  change #[some (arg e i 0),some (.reference (arg e i 1)),some (arg e i 2),word (x.eval e)] = _
  obtain ⟨a,b,c⟩ := all_ h
  rw [a,b,c]; rfl

theorem First.inputs (h : First s pool n i e) : e.slots (Workers.inputs i) = actual s pool n := by
  apply Eq.trans (workers h)
  exact congrArg (actual s pool) (read h)

theorem First.left (h : First s pool n i e) : e.slots (args i (.word (.ref (Workers.left i)))) = actual s pool (half n) := by
  rw [workers h]
  change actual s pool (half (Lane.scalar e i 3)) = _
  rw [read h]

theorem First.right (h : First s pool n i e) : e.slots (args i (.word (.ref (Workers.right i)))) = actual s pool (n-half n) := by
  rw [workers h]
  change actual s pool (Lane.scalar e i 3 - half (Lane.scalar e i 3)) = _
  rw [read h]

theorem First.copyShare (h : First s pool n i e) : e.slots (copy i 0) = raw (share s) := by
  change #[some (arg e i 0),none] = _
  rw [(all_ h).1]; rfl

theorem First.copyToken (h : First s pool n i e) : e.slots (copy i 2) = raw (key s) := by
  change #[some (arg e i 2),none] = _
  rw [(all_ h).2.2]; rfl

theorem First.dropShare (h : First s pool n i e) : e.slots (drop i 0) = alone (share s) := by
  change #[some (arg e i 0)] = _
  rw [(all_ h).1]; rfl

theorem First.dropToken (h : First s pool n i e) : e.slots (drop i 2) = alone (key s) := by
  change #[some (arg e i 2)] = _
  rw [(all_ h).2.2]; rfl

theorem keepProfile (h : Prefix expected slots) : ((keep expected.size).on true).holds expected slots := by
  simp only [keep,Dialogue.Replies.on_uniform]
  intro i hi
  rw [Array.getElem_ofFn]
  exact h.read i (by simpa using hi)

theorem retainProfile (h : Prefix (duplicate x) slots) : (retain.on true).holds (raw x) slots := by
  intro i hi
  have lt : i < 2 := hi
  rw [h.read i lt]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl

theorem releaseProfile (h : Prefix gone slots) : (release.on true).holds expected slots := by
  intro i hi
  have lt : i < 1 := hi
  rw [h.read i lt]
  have : i = 0 := by omega
  subst i; rfl

theorem entered : Prefix xs (entrySlots q xs) := by simp [Prefix,entrySlots]

end Vive.Core.Reference.Library.TaskGroup.Workers
