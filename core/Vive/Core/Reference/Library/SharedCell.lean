-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Logged
import Vive.Core.Reference.Library.SharedCell.Access

/-! Match the selected standard shared-cell clients to their role,
    raw ABI and typed provider transfer. -/
namespace Vive.Core.Reference.Library.SharedCell

structure Handler (p : Checked) (q : CheckedProc) where
  operation : Operation
  binding : Binding p q operation

def assess (p : Checked) (q : CheckedProc) : Option (Result (Handler p q)) :=
  (operation? q.decl.sourceName).map fun op =>
    match bind? p q op with
    | some proof => .ok ⟨op,proof⟩
    | none => .error "the selected provider, buffer transfer or retry paths differ from the shared-cell operation"

end Vive.Core.Reference.Library.SharedCell
