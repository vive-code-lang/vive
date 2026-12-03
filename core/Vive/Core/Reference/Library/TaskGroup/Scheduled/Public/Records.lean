-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Certificate
import Vive.Core.Reference.Library.TaskGroup.Lane.WordRecord

/-! Link an additional kernel proof to the callback method
    actually selected by a group of fixed-width word
    records. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

structure Records (kind : Checked → CheckedProc → Type) (width : Nat) (src : Program) (p : Checked) (q : CheckedProc) where
  group_ : Certificate src p q
  record_ : Lane.WordRecord group_.methods.dispatch.lane.method width
  task : kind p group_.methods.dispatch.lane.method.proc

def records? (width : Nat) (probe : (p : Checked) → (q : CheckedProc) → Option (kind p q))
    (c : Certificate src p q) : Option (Records kind width src p q) := do
  if h : Lane.WordRecord c.methods.dispatch.lane.method width then
    return ⟨c,h,←probe p c.methods.dispatch.lane.method.proc⟩
  none

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
