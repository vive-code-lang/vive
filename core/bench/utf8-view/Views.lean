import Std

namespace Vive.Std.Utf8View

/-- Both additions in get range and the cut in split stay within the anchored
    string. These bounds include an empty subrange at the end of the string. -/
theorem absolute_endpoint (first stop index : UInt64) (ordered : first ≤ stop)
    (within : index ≤ stop - first) :
    (first + index).toNat = first.toNat + index.toNat ∧
    first.toNat + index.toNat ≤ stop.toNat := by
  have room := UInt64.le_iff_toNat_le.mp within
  rw [UInt64.toNat_sub_of_le _ _ ordered] at room
  have order := UInt64.le_iff_toNat_le.mp ordered
  have fit : first.toNat + index.toNat ≤ stop.toNat := by omega
  have limit := UInt64.toNat_lt stop
  exact ⟨by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)], fit⟩

private def window (bytes : List UInt8) (first size : Nat) :=
  (bytes.drop first).take size

/-- A subrange of a subrange addresses the original string's bytes. -/
theorem nested_window (before left middle right after : List UInt8) :
    window (window (before ++ ((left ++ (middle ++ right)) ++ after))
      before.length (left ++ (middle ++ right)).length) left.length middle.length = middle := by
  simp only [window, List.drop_left, List.take_left]

/-- The two checked split results reconstruct the original view in byte order. -/
theorem split_window (bytes : List UInt8) (mid : Nat) :
    bytes.take mid ++ bytes.drop mid = bytes := List.take_append_drop mid bytes

#print axioms absolute_endpoint
#print axioms nested_window
#print axioms split_window
end Vive.Std.Utf8View
