-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core.Result

/-- Evaluate a known result without unfolding the remainder of the computation. -/
@[scoped simp] theorem pure_ok (x : α) : (pure x : Result α) = .ok x := rfl
@[scoped simp] theorem ok_bind (x : α) (f : α → Result β) : (Except.ok x >>= f) = f x := rfl

end Vive.Core.Result
