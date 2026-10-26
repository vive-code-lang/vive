import Std

namespace Vive.Values.Span

/-- Form a subspan without copying. The bounds are relative to the source,
    which may itself start in the middle of an owner. -/
def project (src : Subarray α) (start count : Nat) : Option (Subarray α) :=
  if fits : start + count ≤ src.size then
    some { array := src.array, start := src.start + start, stop := src.start + start + count
           start_le_stop := Nat.le_add_right _ _
           stop_le_array_size := by
             have := src.start_le_stop
             have := src.stop_le_array_size
             simp [Subarray.size] at fits
             omega }
  else none

/-- The recursive value machine stores a generic slice as its backing array
    and the two projected endpoints. Restoring it recovers the same view. -/
theorem restore_endpoints (s : Subarray α) : s.array.toSubarray s.start s.stop = s := by
  rcases s with ⟨cells, first, last, within, bound⟩
  simp [Array.toSubarray, within, bound]

/-- The subtraction guard in the native code accepts exactly the same
    intervals as the reference machine, including empty intervals. -/
theorem guard_agrees (start count capacity : UInt64) :
    (start ≤ capacity ∧ count ≤ capacity - start) ↔
      start.toNat + count.toNat ≤ capacity.toNat := by
  constructor
  · rintro ⟨base, extent⟩
    have room := UInt64.le_iff_toNat_le.mp extent
    rw [UInt64.toNat_sub_of_le _ _ base] at room
    have := UInt64.le_iff_toNat_le.mp base
    omega
  · intro fits
    have base : start ≤ capacity := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨base, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ base]
    omega

theorem read_project {src view : Subarray α} (opened : project src start count = some view) (i : Nat) :
    view[i]? = (if i < count then src[start + i]? else none) := by
  unfold project at opened
  split at opened
  next fits =>
    cases opened
    by_cases inside : i < count
    · rw [if_pos inside, getElem?_pos _ _ (by simp [Subarray.size]; omega),
        getElem?_pos src _ (by omega)]
      have := src.start_le_stop
      have := src.stop_le_array_size
      simp [Subarray.size] at fits
      change some (src.array[(src.start + start) + i]'(by omega)) =
        some (src.array[src.start + (start + i)]'(by omega))
      simp [Nat.add_assoc]
    · rw [if_neg inside, getElem?_neg _ _ (by simp [Subarray.size]; omega)]
  next => contradiction

/-- Even an adaptive query sees the same results on equal selected words. -/
theorem query_agrees {xs ys a b : Subarray α} (left : project xs lo count = some a)
    (right : project ys base count = some b)
    (same : ∀ i, i < count → xs[lo + i]? = ys[base + i]?) (query : (Nat → Option α) → β) :
    query (fun i => a[i]?) = query (fun i => b[i]?) := by
  apply congrArg query
  funext i
  rw [read_project left, read_project right]
  split <;> simp_all

end Vive.Values.Span
