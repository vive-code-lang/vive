import Vive.Core.Span
import Vive.Core.Reference.Operations

namespace Vive.Std.SliceMatch
open Vive.Core Vive.Core.Reference

/-- Forward comparisons stop at the first mismatch. -/
def allFrom (holds : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 => holds i && allFrom holds (i+1) fuel

theorem allFrom_iff (holds : Nat → Bool) (i count : Nat) :
    allFrom holds i count = true ↔ ∀ j, i ≤ j → j < i+count → holds j = true := by
  induction count generalizing i with
  | zero =>
    simp only [allFrom, Nat.add_zero, true_iff]
    intro j lower upper
    omega
  | succ count ih =>
    rw [allFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨head, tail⟩ j lower upper
      by_cases first : i = j
      · simpa [← first] using head
      · exact tail j (by omega) (by omega)
    · intro h
      exact ⟨h i (by omega) (by omega), fun j lower upper => h j (by omega) (by omega)⟩

/-- The edge loop checks exactly the requested leading or trailing positions.
    A longer pattern is rejected before any element comparison. -/
theorem edge_matches (eqAt : Nat → Nat → Bool) (len k : Nat) (back : Bool) :
    (decide (k ≤ len) && allFrom (fun i => eqAt ((if back then len-k else 0)+i) i) 0 k) = true ↔
    k ≤ len ∧ ∀ i, i < k → eqAt ((if back then len-k else 0)+i) i = true := by
  simp [allFrom_iff]

/-- Removing a matched prefix or suffix produces a subrange of the haystack.
    The unsigned subtraction and both inclusive boundary cases fit. -/
theorem strip_fits (src : Subarray Value) (n k : UInt64) (size : n.toNat = src.size)
    (fits : k ≤ n) (back : Bool) :
    (if back then 0 else k.toNat) + (n-k).toNat ≤ src.size := by
  rw [UInt64.toNat_sub_of_le _ _ fits]
  have := UInt64.le_iff_toNat_le.mp fits
  cases back <;> simp <;> omega

/-- The actual Reference open leaves both inputs and memory unchanged. Every
    returned element is the element at the translated index of the haystack,
    even when the pattern itself borrows an overlapping range. -/
theorem strip_origin (data pat rest : Subarray Value) (start count : UInt64)
    (opened : Span.project data start.toNat count.toNat = some rest) :
    runOp policy #[some (.slice data.array data.start data.stop),
                  some (.slice pat.array pat.start pat.stop), none] mem
      (.openSlice 2 0 (.lit start) (.lit count)) =
      .ok ⟨true, #[some (.slice data.array data.start data.stop),
                  some (.slice pat.array pat.start pat.stop),
                  some (.slice rest.array rest.start rest.stop)], mem⟩ ∧
    ∀ i, rest[i]? = (if i < count.toNat then data[start.toNat + i]? else none) := by
  constructor
  · simp [runOp, liveAt, readArg, Span.restore_endpoints, opened, bind, Except.bind, pure, Except.pure]
  · exact Span.read_project opened

end Vive.Std.SliceMatch
