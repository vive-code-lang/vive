-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Direction

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

/-- Result of the full view sort. A singleton or empty range needs no
    element reads, so cannot refuse even if a field is malformed. -/
structure Complete (o : Order α) (n : Nat) (xs : Sequence α) (ok : Bool) (ys : Sequence α) : Prop where
  permutation : Permutation n xs ys
  ordered : ok = true → Sorted o ys n
  small : n ≤ 1 → ok = true

theorem Complete.of_large (large : 1 < n) (result : ResultRange o 0 n xs ok ys) : Complete o n xs ok ys :=
  ⟨result.edits.moves.permutation,fun tag => (result.sorted tag).all,by omega⟩

theorem Complete.refused (large : 1 < n) (edits : Moves n xs ys) : Complete o n xs false ys :=
  ⟨edits.permutation,by simp,by omega⟩

theorem Complete.success (edits : Moves n xs ys) (sorted : Sorted o ys n) : Complete o n xs true ys :=
  ⟨edits.permutation,fun _ => sorted,fun _ => rfl⟩

def View.input (v : View α) : Slots := #[v.slot]

abbrev PC (_g : Kernel p q) (pol : RunPolicy) := At p pol q 15

def ResultView (v : View α) (m : Memory) := v.exit v.input (Complete v.order v.n (v.read m))

theorem View.position {v : View α} (h : v.whole) (i : Nat) : v.pos i = i := by simp [pos,h.1]

namespace Reverse

/-- The first and last k positions hold their reflections. -/
def target (n k i : Nat) := if i < k ∨ n-k ≤ i then n-1-i else i
def Progress (xs ys : Sequence α) (n k : Nat) := ∀ i < n, ys i = xs (target n k i)

theorem Progress.begin : Progress xs xs n 0 := by
  intro i hit
  simp [target,show ¬n ≤ i by omega]

theorem Progress.step (h : Progress xs ys n k) (inside : k < n/2) : Progress xs (swap ys k (n-1-k)) n (k+1) := by
  intro i hit
  by_cases low : i = k
  · subst i
    rw [swap_left,h _ (by omega)]
    congr 1
    unfold target
    split <;> split <;> omega
  by_cases high : i = n-1-k
  · subst i
    rw [swap_right,h _ (by omega)]
    congr 1
    unfold target
    split <;> split <;> omega
  rw [swap_away low high,h i hit]
  congr 1
  unfold target
  split <;> split <;> omega

theorem Progress.finished (h : Progress xs ys n k) (done : n/2 ≤ k) (inside : i < n) : ys i = xs (n-1-i) := by
  rw [h i inside]
  congr 1
  unfold target
  split <;> omega

theorem Progress.sorted (h : Progress xs ys n k) (done : n/2 ≤ k) (down : Sorted o.flip xs n) : Sorted o ys n := by
  intro i j le below
  rw [h.finished done (i := i) (by omega),h.finished done below]
  exact down _ _ (by omega) (by omega)

private def state (v : View α) (i : Nat) (s : Bank) :=
  (((s.set 0 v.slot).set 5 (reg (v.n-1))).set 6 (reg (v.n/2))).set 8 (reg i)

def args (v : View α) (s : Bank) := (s.set 0 v.slot).set 1 (reg (v.pos v.n))

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v) (whole : v.whole)
  (large : 1 < v.n) (down : Sorted v.order.flip (v.read initial) v.n)

include a whole large down in
private theorem loop {m : Memory} {i : Nat} (fit : i < UInt64.size) (ready : v.ready m)
    (moves : Moves v.n (v.read initial) (v.read m)) (progress : Progress (v.read initial) (v.read m) v.n i)
    (b : Bank) : PC g pol 14 m (state v i b) (ResultView v initial) := by
  have bound := v.sized
  refine At.lt (g.sort.site 14) (j := v.n/2) fit (by omega) rfl rfl ?_ ?_
  · intro inside
    let j := v.n-1-i
    have left : i < v.n := by omega
    have right : j < v.n := by omega
    refine At.write (g.sort.site 15) 7 i.toUInt64 rfl ?_
    refine At.compute (g.sort.site 16) 9 (Library.word_sub (a := v.n-1) (b := i) (by omega)) rfl ?_
    refine a.exchange (g.sort.site 17) ready left right ?_ ?_ ?_
    · rw [View.swapArgs,View.position whole,View.position whole]
      rfl
    · intro t valid same
      have changed : Moves v.n (v.read initial) (v.read t) := moves.trans (same ▸ .next left right .same)
      have mirrored : Progress (v.read initial) (v.read t) v.n (i+1) := same ▸ progress.step inside
      refine At.compute (g.sort.site 18) 8 (inc i) rfl (At.jump (g.sort.site 19) ?_)
      exact At.rebase (loop (by omega) valid changed mirrored) rfl
    · intro deny
      exact At.finish (g.sort.site 31) v.input rfl ⟨rfl,ready,fun _ => deny,.refused large moves⟩
  · intro complete
    exact At.finish (g.sort.site 20) v.input rfl
      ⟨rfl,ready,by simp,.success moves (progress.sorted (by omega) down)⟩
termination_by v.n-i
decreasing_by omega

include a whole large down in
theorem run (ready : v.ready initial) (s : Bank) : PC g pol 11 initial (args v s) (ResultView v initial) := by
  have last : (v.pos v.n).toUInt64 - 1 = (v.n-1).toUInt64 := by
    rw [View.position whole]; exact Library.word_sub (b := 1) (by omega)
  have half_ : (v.pos v.n).toUInt64 >>> 1 = (v.n/2).toUInt64 := by rw [View.position whole]; exact half v.sized
  refine At.compute (g.sort.site 11) 5 last rfl ?_
  refine At.compute (g.sort.site 12) 6 half_ rfl ?_
  refine At.write (g.sort.site 13) 8 0 rfl ?_
  exact At.rebase (loop g a whole large down (i := 0) (by decide) ready .same .begin) rfl

end Reverse

end ViveProofs.Libraries.IndexedSort
