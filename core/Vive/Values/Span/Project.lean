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

end Vive.Values.Span
