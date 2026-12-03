-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.IndexedSort

/-- Indices of the two possible children in a zero-based binary heap. -/
def Child (p c : Nat) := c = 2*p+1 ∨ c = 2*p+2

theorem Child.higher (h : Child p c) : p < c := by unfold Child at h; omega

theorem Child.unique (h : Child p c) (h' : Child q c) : p = q := by unfold Child at *; omega

def Heap (ord : Order α) (xs : Sequence α) (first stop : Nat) :=
  ∀ p c, first ≤ p → Child p c → c < stop → ord.le (xs c) (xs p)

theorem Heap.empty : Heap ord xs (n/2) n := by
  intro p c below child bound
  unfold Child at child
  omega

theorem Heap.maximum (h : Heap ord xs 0 n) (inside : j < n) : ord.le (xs j) (xs 0) := by
  by_cases root : j = 0
  · subst j
    exact ord.refl _
  let p := (j-1)/2
  have child : Child p j := by unfold Child p; omega
  exact ord.trans (h p j (Nat.zero_le _) child inside) (maximum h (Nat.lt_trans child.higher inside))
termination_by j
decreasing_by exact child.higher

/-- The selected child dominates every existing sibling. -/
structure Best (ord : Order α) (xs : Sequence α) (n p c : Nat) : Prop where
  child : Child p c
  inside : c < n
  largest : ∀ k, Child p k → k < n → ord.le (xs k) (xs c)

theorem Best.left (inside : 2*i+1 < n)
    (ge : 2*i+2 < n → o.le (xs (2*i+2)) (xs (2*i+1))) : Best o xs n i (2*i+1) := by
  refine ⟨.inl rfl,inside,?_⟩
  rintro k (rfl|rfl) h
  · exact o.refl _
  · exact ge h

theorem Best.right (inside : 2*i+2 < n)
    (ge : o.le (xs (2*i+1)) (xs (2*i+2))) : Best o xs n i (2*i+2) := by
  refine ⟨.inr rfl,inside,?_⟩
  rintro k (rfl|rfl) _
  · exact ge
  · exact o.refl _

/-- Only the current parent's outgoing edges may violate heap order.
    Its own parent already dominates the candidate grandchildren. -/
structure Gap (ord : Order α) (xs : Sequence α) (first stop current : Nat) : Prop where
  active : first ≤ current
  other : ∀ p c, first ≤ p → p ≠ current → Child p c → c < stop → ord.le (xs c) (xs p)
  above : ∀ p c, first ≤ p → Child p current → Child current c → c < stop → ord.le (xs c) (xs p)

theorem Heap.begin (heap : Heap ord xs (k+1) n) : Gap ord xs k n k := by
  refine ⟨by omega,fun p c pos ne ch in_ => heap p c (by omega) ch in_,?_⟩
  intro p _ pos child
  have := child.higher
  omega

theorem Gap.close (h : Gap ord xs first stop i)
    (root : ∀ c, Child i c → c < stop → ord.le (xs c) (xs i)) : Heap ord xs first stop := by
  intro p c pos child bound
  by_cases at_ : p = i
  · subst p; exact root c child bound
  exact h.other p c pos at_ child bound

theorem Gap.descend (h : Gap ord xs first n i) (b : Best ord xs n i j) (better : ord.le (xs i) (xs j)) :
    Gap ord (swap xs i j) first n j := by
  have below := b.child.higher
  have active := h.active
  refine ⟨by omega,?_,?_⟩
  · intro p c hp different child inside
    have down := child.higher
    by_cases top : p = i
    · subst p
      rw [swap_left]
      by_cases chosen : c = j
      · subst c
        simpa using better
      rw [swap_away (by omega) chosen]
      exact b.largest _ child inside
    rw [swap_away top different]
    by_cases higher : c = i
    · subst c
      rw [swap_left]
      exact h.above p j hp child b.child b.inside
    have ne : c ≠ j := by
      intro eq
      subst c
      exact top (child.unique b.child)
    rw [swap_away higher ne]
    exact h.other p c hp top child inside
  · intro p c hp to_ from_ inside
    have pos := from_.higher
    have parent := to_.unique b.child
    subst p
    rw [swap_left,swap_away (by omega) (by omega)]
    exact h.other j c (by omega) (by omega) from_ inside

inductive Sift {α : Type} (ord : Order α) (end_ : Nat) : Sequence α → Nat → Bool → Sequence α → Prop
  | refused : Sift ord end_ xs i false xs
  | done (holds : ∀ c, Child i c → c < end_ → ord.le (xs c) (xs i)) : Sift ord end_ xs i true xs
  | down (best : Best ord xs end_ i j) (higher : ord.le (xs i) (xs j))
      (more : Sift ord end_ (swap xs i j) j ok ys) : Sift ord end_ xs i ok ys

theorem Sift.moves (h : Sift ord n xs i ok ys) : Moves n xs ys := by
  induction h with
  | refused | done => exact .same
  | down b _ _ ih => exact .next (Nat.lt_trans b.child.higher b.inside) b.inside ih

theorem Sift.fills (h : Sift ord n xs i ok ys) (g : Gap ord xs first n i) (yes : ok = true) :
    Heap ord ys first n := by
  induction h with
  | refused => contradiction
  | done ready => exact g.close ready
  | down b better _ ih => exact ih (g.descend b better) yes

/-- Descending construction sifts the remaining parents from right to left. -/
inductive Construct {α : Type} (o : Order α) (n : Nat) : Nat → Sequence α → Bool → Sequence α → Prop
  | done : Construct o n 0 xs true xs
  | refused (h : Sift o n xs i false ys) : Construct o n (i+1) xs false ys
  | step (h : Sift o n xs i true mid) (rest : Construct o n i mid ok ys) : Construct o n (i+1) xs ok ys

theorem Construct.moves (h : Construct o n i xs ok ys) : Moves n xs ys := by
  induction h with
  | done => exact .same
  | refused one => exact one.moves
  | step one _ ih => exact one.moves.trans ih

theorem Construct.heap (h : Construct o n i xs ok ys) (base : Heap o xs i n) (success : ok = true) :
    Heap o ys 0 n := by
  induction h with
  | done => exact base
  | refused => contradiction
  | step one _ ih => exact ih (one.fills base.begin rfl) success

/-- Each element of the final suffix dominates every earlier element. -/
def Suffix (o : Order α) (xs : Sequence α) (stop n : Nat) :=
  ∀ i j, i ≤ j → stop ≤ j → j < n → o.le (xs i) (xs j)

theorem Suffix.empty : Suffix o xs n n := by intro _ _ _ _ _; omega

theorem Suffix.permute (h : Suffix o xs stop n) (perm : Permutation stop xs ys) : Suffix o ys stop n := by
  obtain ⟨f,_,_,_,mem,fix_,same⟩ := perm
  intro i j lt ge max_
  rw [same i,same j,fix_ j ge]
  apply h (f i) j _ ge max_
  by_cases small : i < stop
  · exact Nat.le_trans (Nat.le_of_lt (mem i small)) ge
  · rwa [fix_ i (by omega)]

theorem Heap.replaceHead (h : Heap o xs 0 (k+1)) : Gap o (swap xs 0 k) 0 k 0 := by
  apply Heap.begin
  intro p c low ch hi
  have order := ch.higher
  rw [swap_away (by omega) (by omega),swap_away (by omega) (by omega)]
  exact h _ _ (by omega) ch (by omega)

/-- Moving the heap maximum to its final position grows the ordered suffix. -/
theorem Suffix.maximum (s : Suffix o xs (k+1) n) (h : Heap o xs 0 (k+1)) :
    Suffix o (swap xs 0 k) k n := by
  intro i j lt ge hi
  by_cases root : j = k
  · subst j
    rw [swap_right]
    apply h.maximum
    apply exchange_inside <;> omega
  · apply (s.permute (Moves.next (i := 0) (j := k) (by omega) (by omega) .same).permutation) _ _ lt (by omega) hi

theorem Suffix.finished (h : Suffix o xs k n) (small : k ≤ 1) : Sorted o xs n := by
  intro i j le hi
  by_cases same : i = j
  · subst i; exact o.refl _
  exact h i j le (by omega) hi

inductive Extract {α : Type} (o : Order α) : Nat → Sequence α → Bool → Sequence α → Prop
  | done (last : k ≤ 1) : Extract o k xs true xs
  | refuse : Extract o k xs false xs
  | refused (h : Sift o k (swap xs 0 k) 0 false ys) : Extract o (k+1) xs false ys
  | step (h : Sift o k (swap xs 0 k) 0 true mid)
      (rest : Extract o k mid ok ys) : Extract o (k+1) xs ok ys

theorem Extract.moves (h : Extract o n xs ok ys) : Moves n xs ys := by
  induction h with
  | done | refuse => exact .same
  | refused one => exact .next (by omega) (by omega) (one.moves.extend (by omega))
  | step one _ ih => exact .next (by omega) (by omega) ((one.moves.trans ih).extend (by omega))

theorem Extract.sorted (h : Extract o k xs ok ys) (heap : Heap o xs 0 k) (suffix : Suffix o xs k n)
    (done : ok = true) : Sorted o ys n := by
  induction h with
  | done last => exact suffix.finished last
  | refuse | refused => contradiction
  | step one _ ih =>
    exact ih (one.fills heap.replaceHead rfl)
      ((suffix.maximum heap).permute one.moves.permutation) done

inductive HeapFrom {α : Type} (o : Order α) (n start : Nat) : Sequence α → Bool → Sequence α → Prop
  | refused (build : Construct o n start xs false ys) : HeapFrom o n start xs false ys
  | extract (build : Construct o n start xs true mid) (out : Extract o n mid ok ys) : HeapFrom o n start xs ok ys

abbrev HeapSort (o : Order α) (n : Nat) := HeapFrom o n (n/2)

theorem HeapFrom.before (one : Sift o n xs k true mid) (more : HeapFrom o n k mid ok ys) :
    HeapFrom o n (k+1) xs ok ys := by
  cases more with
  | refused build => exact .refused (.step one build)
  | extract build out => exact .extract (.step one build) out

theorem HeapSort.moves (h : HeapSort o n xs ok ys) : Moves n xs ys := by
  cases h with
  | refused build => exact build.moves
  | extract build out => exact build.moves.trans out.moves

theorem HeapSort.sorted (h : HeapSort o n xs true ys) : Sorted o ys n := by
  cases h with
  | extract build out => exact out.sorted (build.heap .empty rfl) .empty rfl

end ViveProofs.Libraries.IndexedSort
