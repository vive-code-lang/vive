import Vive.Core.IR

namespace Vive.Std.BorrowedOwnerOrder
open Vive.Core

/-- After unequal words are observed, the equal ordering outcome is unreachable. -/
theorem mismatch (left right : UInt64) (different : left ≠ right) :
    (if Vive.Core.IR.Cmp.eval .lt left right then 0 else 2) = Vive.Core.IR.Bin.eval .order left right := by
  by_cases less : left < right <;> simp [Vive.Core.IR.Cmp.eval, Vive.Core.IR.Bin.eval, less, different]

end Vive.Std.BorrowedOwnerOrder
