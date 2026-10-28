import Vive.Values.IR

namespace Vive.Std.BorrowedOwnerOrder
open Vive.Values

/-- After unequal words are observed, the equal ordering outcome is unreachable. -/
theorem mismatch (left right : UInt64) (different : left ≠ right) :
    (if Cmp.eval .lt left right then 0 else 2) = Bin.eval .order left right := by
  by_cases less : left < right <;> simp [Cmp.eval, Bin.eval, less, different]

end Vive.Std.BorrowedOwnerOrder
