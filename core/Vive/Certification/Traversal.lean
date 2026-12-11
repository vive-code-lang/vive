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

end Vive.Certification
