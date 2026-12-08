-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.IndexedSort

inductive Exit where
  | complete
  | stopped
  | refused
  deriving Repr, DecidableEq

/-- Ignoring the one element being inserted gives a sorted run.
    The insertion candidate precedes everything to its right. -/
structure Hole (o : Order α) (xs : Sequence α) (n k : Nat) : Prop where
  remaining : ∀ i j, i ≤ j → j < n → i ≠ k → j ≠ k → o.le (xs i) (xs j)
  upper : ∀ j, k < j → j < n → o.le (xs k) (xs j)

theorem Sorted.opened (h : Sorted o xs n) : Hole o xs (n+1) n := by
  constructor
  · intro i j lo hi _ ne
    exact h i j lo (by omega)
  · intro j lt hi; omega

theorem Hole.close (h : Hole o xs n k) (fits : ∀ p, p+1 = k → o.le (xs p) (xs k)) : Sorted o xs n := by
  intro i j le hi
  by_cases same : i = j
  · subst j; exact o.refl _
  by_cases first : i = k
  · subst i; exact h.upper j (by omega) hi
  by_cases last : j = k
  · subst j
    exact o.trans (h.remaining i (k-1) (by omega) (by omega) first (by omega)) (fits (k-1) (by omega))
  exact h.remaining i j le hi first last

theorem Hole.previous (h : Hole o xs n (p+1)) (early : o.le (xs (p+1)) (xs p)) :
    Hole o (swap xs (p+1) p) n p := by
  constructor
  · intro i j order range hi hj
    by_cases left : i = p+1
    · subst i
      rw [swap_left]
      by_cases right : j = p+1
      · subst j; rw [swap_left]; exact o.refl _
      rw [swap_away right hj]
      exact h.remaining _ _ (by omega) range (by omega) right
    rw [swap_away left hi]
    by_cases right : j = p+1
    · subst j
      rw [swap_left]
      exact h.remaining _ _ (by omega) (by omega) left (by omega)
    rw [swap_away right hj]
    exact h.remaining i j order range left right
  · intro j gt range
    rw [swap_right]
    by_cases same : j = p+1
    · subst j; rw [swap_left]; exact early
    rw [swap_away same (by omega)]
    exact h.upper _ (by omega) range

/-- Maximum total number of repairs allowed at insertion index i. -/
def credit (i : Nat) := 8 + i/16

/-- Natural byte views that always decode can repair one misplaced
    resident in a linear number of exchanges. Other providers preserve the
    original allowance and its effect on observed calls or malformed rows. -/
def allowance (plain : Bool) (i : Nat) := if plain then i+1 else credit i

theorem allowance_mono (h : i ≤ j) : allowance plain i ≤ allowance plain j := by
  cases plain <;> simp [allowance, credit] <;> omega

def charge (probe : Bool) (used : Nat) := if probe then used+1 else used

/-- The next insertion is at index i. Its candidate is currently at j,
    after 'spent' charged exchanges in the whole pass. -/
inductive Pass {α : Type} (plain : Bool) (o : Order α) (n : Nat) (probe : Bool) :
    Nat → Nat → Nat → Sequence α → Exit → Sequence α → Nat → Prop
  | done (hi : n ≤ i) : Pass plain o n probe i i spent xs .complete xs spent
  | refused (range : i < n) : Pass plain o n probe i j spent xs .refused xs spent
  | stopped (testing : probe = true) (range : i < n) (needs : o.le (xs (p+1)) (xs p)) (exhausted : allowance plain i ≤ spent) :
      Pass plain o n probe i (p+1) spent xs .stopped xs spent
  | advance (range : i < n) (fits : ∀ p, p+1 = j → o.le (xs p) (xs j))
      (next : Pass plain o n probe (i+1) (i+1) spent xs st ys total) : Pass plain o n probe i j spent xs st ys total
  | shift (range : i < n) (pos : p+1 ≤ i) (earlier : o.le (xs (p+1)) (xs p)) (allow : probe = true → spent < allowance plain i)
      (next : Pass plain o n probe i p (charge probe spent) (swap xs (p+1) p) st ys total) :
      Pass plain o n probe i (p+1) spent xs st ys total

theorem Pass.small (h : Pass plain o n probe i j k xs st ys total) (high : n ≤ i) : st = .complete := by
  cases h <;> first | rfl | omega

theorem Pass.unlimited (h : Pass plain o n false i j k xs st ys total) : st ≠ .stopped := by
  induction h with
  | done | refused => decide
  | stopped => contradiction
  | advance _ _ _ ih | shift _ _ _ _ _ ih => exact ih

theorem Pass.moves (h : Pass plain o n probe i j k xs st ys total) : Moves n xs ys := by
  induction h with
  | done | refused | stopped => exact .same
  | advance _ _ _ ih => exact ih
  | shift range pos _ _ _ ih => exact .next (by omega) (by omega) ih

theorem Pass.budget (h : Pass plain o n true i j k xs st ys total) (limit : k ≤ allowance plain (n-1)) :
    total ≤ allowance plain (n-1) := by
  induction h with
  | done | refused | stopped => exact limit
  | advance _ _ _ ih => exact ih limit
  | shift range _ _ allow _ ih => exact ih (Nat.le_trans (allow rfl) (allowance_mono (by omega)))

theorem Pass.sorted (h : Pass plain o n probe i j k xs st ys total) (base : Hole o xs (i+1) j)
    (done : st = .complete) : Sorted o ys n := by
  induction h with
  | done high => exact fun x y lt bound => base.remaining x y lt (by omega) (by omega) (by omega)
  | refused | stopped => contradiction
  | advance _ fits _ ih => exact ih (base.close fits).opened done
  | shift _ _ cmp _ _ ih => exact ih (base.previous cmp) done

abbrev Probe (plain : Bool) (o : Order α) (n : Nat) := Pass plain o n true 1 1 0

theorem Probe.budget (h : Probe plain o n xs st ys total) : total ≤ (if plain then n else 8+(n-1)/16) := by
  cases plain
  · exact Pass.budget h (Nat.zero_le _)
  · cases n with
    | zero => cases h <;> omega
    | succ n => exact Pass.budget h (Nat.zero_le _)

theorem Sorted.singleton : Sorted o xs 1 := by
  intro i j le bound
  have eq : i = j := by omega
  subst i; exact o.refl _

structure Repaired (plain : Bool) (o : Order α) (lo hi : Nat) (probe : Bool) (xs : Sequence α) (state : Exit) (ys : Sequence α) : Prop where
  edits : Edits lo hi xs ys
  sorted : state = .complete → OrderedRange o lo hi ys
  stopped : state = .stopped → probe = true
  small : hi ≤ lo+1 → state = .complete
  history : ∃ used, Pass plain o (hi-lo) probe 1 1 0 (shift xs lo) state (shift ys lo) used

theorem Pass.repaired {xs ys : Sequence α} (pass : Pass plain o (hi-lo) probe 1 1 0 (IndexedSort.shift xs lo) st (IndexedSort.shift ys lo) used)
    (ordered : lo ≤ hi) (edits : Edits lo hi xs ys) : Repaired plain o lo hi probe xs st ys := by
  refine ⟨edits,?_,?_,?_,⟨used,pass⟩⟩
  · intro tag
    simpa [Nat.sub_add_cancel ordered] using OrderedRange.of_shift (pass.sorted Sorted.singleton.opened tag)
  · intro halt
    cases probe with
    | true => rfl
    | false => exact (pass.unlimited halt).elim
  · intro few
    exact pass.small (by omega)

end ViveProofs.Libraries.IndexedSort
