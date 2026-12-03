-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Result

/-! Retain the paired methods and both concrete callback
    assessments for a selected public pair. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

structure Certificate (p : Checked) (q : CheckedProc) where
  pair : Pair p q
  linked : Linked pair

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let pair ← pair? p q
  return ⟨pair,←link? pair⟩

end Vive.Core.Reference.Library.TaskPair.Cooperative
