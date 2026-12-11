-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Certification

/-- Check members in order. The proof continuation is erased, so an
    ordinary successful step can tail-call the next one. -/
def all [Monad m] {P : α → Prop} (check : (x : α) → m (PLift (P x)))
    (xs : List α) : m (PLift (∀ x ∈ xs, P x)) :=
  go xs id
where
  go {goal : Prop} (rest : List α) (finish : (∀ x ∈ rest, P x) → goal) : m (PLift goal) := do
    match rest with
    | [] => return ⟨finish (by simp)⟩
    | x :: tail =>
      let head ← check x
      go tail fun later => finish (List.forall_mem_cons.mpr ⟨head.down,later⟩)

/-- Check every position in ascending order without allocating an index list. -/
def indices [Monad m] {P : Fin n → Prop} (check : (i : Fin n) → m (PLift (P i))) :
    m (PLift (∀ i, P i)) :=
  go 0 (by simp)
where
  go (pos : Nat) (done : ∀ i : Fin n, i.val < pos → P i) : m (PLift (∀ i, P i)) := do
    if inside : pos < n then
      let here ← check ⟨pos,inside⟩
      go (pos+1) fun i h => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with before | same
        · exact done i before
        · simpa only [←same] using here.down
    else return ⟨fun i => done i (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_gt inside))⟩
  termination_by n - pos

/-- An array certificate gives the obligation directly at each successful
    indexed lookup. Its decision walks the array in order. -/
def Every (xs : Array α) (P : Nat → α → Prop) : Prop :=
  ∀ ⦃i x⦄, xs[i]? = some x → P i x

@[inline] instance (xs : Array α) (P : Nat → α → Prop) [∀ i x, Decidable (P i x)] :
    Decidable (Every xs P) :=
  decidable_of_iff (xs.size.all fun i _ => decide (P i xs[i])) (by
    rw [Nat.all_eq_finRange_all, List.all_eq_true]
    constructor
    · intro ok i x hit
      obtain ⟨h,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
      let j : Fin xs.size := ⟨i,h⟩
      exact of_decide_eq_true (ok j (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · intro ok i _
      exact decide_eq_true (ok (Array.getElem?_eq_getElem i.isLt)))

/-- Specialize hot list predicates without allocating a closure per traversal.
    Enable this decision locally where the caller can inline the predicate. -/
@[specialize] def decideAll {P : α → Prop} [DecidablePred P] :
    (xs : List α) → Decidable (∀ x ∈ xs, P x)
  | [] => isTrue (by simp)
  | x :: xs =>
    if yes : P x then
      letI := decideAll (P := P) xs
      decidable_of_iff (∀ x ∈ xs, P x) (by simp [yes])
    else isFalse (by simp [yes])

end Vive.Certification
