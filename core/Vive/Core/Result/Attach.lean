-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core.Result

/-- Keep the equality needed to certify the next step, or propagate the original error. -/
def attach (r : Result α) : Result {v // r = .ok v} :=
  match r with
  | .error why => .error why
  | .ok v => .ok ⟨v,rfl⟩

theorem attach_ok {r : Result α} (h : r = .ok v) : attach r = .ok ⟨v,h⟩ := by
  cases h
  rfl

end Vive.Core.Result
