import Init.Data.List.Lemmas

namespace Vive.Std.DequeSearchBy

/-- A hit on the preliminary comparison names the first original resident
    of the back run and lies strictly within the logical ring. -/
theorem boundary (front back : List α) (nonempty : 0 < back.length) :
    front.length < (front ++ back).length ∧
      (front ++ back)[front.length]? = back[0]? := by
  constructor
  · simp only [List.length_append]
    omega
  · simp [List.getElem?_append]

/-- Retaining a back-run interval adds its physical split exactly once. Both
    a matching position and the one-past insertion index stay in range. -/
theorem back_position (front back : List α) (index : Nat) (within : index ≤ back.length) :
    front.length+index ≤ (front ++ back).length ∧
      (front ++ back)[front.length+index]? = back[index]? := by
  constructor
  · simp only [List.length_append]
    omega
  · rw [List.getElem?_append_right (by omega : front.length ≤ front.length+index)]
    rw [show front.length+index-front.length = index by omega]

#print axioms boundary
#print axioms back_position
end Vive.Std.DequeSearchBy
