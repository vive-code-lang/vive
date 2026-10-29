import Lean

namespace Vive.Std.OrderedRetain

/-- The first `r % k` children have one more key than the others. -/
def childKeys (r k i : Nat) : Nat := r / k + if i < r % k then 1 else 0

theorem children_conserve (r k : Nat) (positive : 0 < k) :
    k * (r/k) + min k (r%k) = r := by
  rw [Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt r positive)), Nat.add_comm]
  exact Nat.mod_add_div r k

theorem child_bounds (r k lo hi i : Nat) (positive : 0 < k)
    (lower : k*lo ≤ r) (upper : r ≤ k*hi) :
    lo ≤ childKeys r k i ∧ childKeys r k i ≤ hi := by
  have lq : lo ≤ r/k := (Nat.le_div_iff_mul_le positive).2 (by simpa [Nat.mul_comm] using lower)
  have split := Nat.mod_add_div r k
  have uq : r/k ≤ hi := by
    by_cases fits : r/k ≤ hi
    · exact fits
    · have h := Nat.mul_le_mul_left k (show hi+1 ≤ r/k by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
  unfold childKeys
  by_cases more : i < r%k
  · simp only [if_pos more]
    have : r/k < hi := by
      by_cases fits : r/k < hi
      · exact fits
      · have h := Nat.mul_le_mul_left k (show hi ≤ r/k by omega)
        omega
    omega
  · simp only [if_neg more, Nat.add_zero]
    exact ⟨lq,uq⟩

def childCount (total unit minimum : Nat) : Nat :=
  max minimum (total/unit + if total%unit = 0 then 0 else 1)

/-- Every chosen fanout fits in the physical ten-child node. Its children
    have enough combined capacity for all residents and separators. -/
theorem fanout_capacity (t u m : Nat) (positive : 0 < u) (bound : t ≤ 10*u) (lower : m ≤ 10) :
    m ≤ childCount t u m ∧ childCount t u m ≤ 10 ∧ t ≤ childCount t u m*u := by
  let q := t/u
  let r := t%u
  have split : r+u*q=t := Nat.mod_add_div t u
  have smaller : r < u := Nat.mod_lt _ positive
  have quota : q ≤ 10 := by
    by_cases fits : q ≤ 10
    · exact fits
    · have h := Nat.mul_le_mul_left u (show 10+1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
  by_cases empty : r=0
  · have value : childCount t u m = max m q := by
      have zero : t%u = 0 := empty
      simp [childCount,q,zero]
    rw [value]
    refine ⟨Nat.le_max_left ..,Nat.max_le_of_le_of_le lower quota,?_⟩
    have h := Nat.mul_le_mul_right u (Nat.le_max_right m q)
    rw [Nat.mul_comm q u] at h
    omega
  · have capacity : q < 10 := by
      by_cases fits : q < 10
      · exact fits
      · have h := Nat.mul_le_mul_left u (show 10 ≤ q by omega)
        omega
    have value : childCount t u m = max m (q+1) := by
      have nonzero : t%u ≠ 0 := empty
      simp [childCount,q,nonzero]
    rw [value]
    refine ⟨Nat.le_max_left ..,Nat.max_le_of_le_of_le lower (by omega),?_⟩
    have h := Nat.mul_le_mul_right u (Nat.le_max_right m (q+1))
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q u] at h
    omega

/-- The same fanout gives every child its required minimum capacity. At a
    nonroot the five mandatory children already fit. Rounding the large
    capacity upwards cannot crowd out the smaller child minimum. -/
theorem fanout_minimum (t u m v : Nat) (positive : 0 < u) (atLeastOne : 1 ≤ m)
    (room : m*v ≤ t) (spread : v+v ≤ u) : childCount t u m*v ≤ t := by
  have division := Nat.mod_add_div t u
  unfold childCount
  by_cases small : t/u + (if t%u=0 then 0 else 1) ≤ m
  · simpa [Nat.max_eq_left small] using room
  · rw [Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge small))]
    by_cases exactFit : t%u=0
    · simp only [if_pos exactFit,Nat.add_zero]
      have h := Nat.mul_le_mul_left (t/u) (show v ≤ u by omega)
      rw [Nat.mul_comm (t/u) u] at h
      omega
    · simp only [if_neg exactFit]
      have nonzero : 0 < t/u := by
        simp only [if_neg exactFit] at small
        omega
      calc
        (t/u+1)*v ≤ (t/u+t/u)*v := Nat.mul_le_mul_right _ (by omega)
        _ = t/u*v+t/u*v := Nat.add_mul _ _ _
        _ = t/u*(v+v) := (Nat.mul_add _ _ _).symm
        _ ≤ t/u*u := Nat.mul_le_mul_left _ spread
        _ ≤ t := by rw [Nat.mul_comm]; omega

/-- Each nonroot node owns at least four entries. The existing arena has
    space for the sentinel, the packed root and every other node. -/
theorem packed_nodes_fit (nodes residents capacity : Nat)
    (occupied : 4*(nodes-1) ≤ residents) (fits : residents ≤ capacity) :
    20*(nodes+1) ≤ 20*(capacity/4+3) := by omega

#print axioms children_conserve
#print axioms child_bounds
#print axioms fanout_capacity
#print axioms fanout_minimum
#print axioms packed_nodes_fit
end Vive.Std.OrderedRetain
