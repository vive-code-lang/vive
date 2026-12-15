-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Core.Reference.Library.SharedCell.Edit
import Vive.Core.Reference.Library.SharedCell.Creation.Balance

/-! Match the selected standard shared-cell clients to their role,
    raw ABI and typed provider transfer. -/
namespace Vive.Core.Reference.Library.SharedCell

def Creation.assess (p : Checked) (q : CheckedProc) : Option (Result (Creation.Certificate p q)) :=
  if Identifier.short q.decl.sourceName = "shared_new" then
    some <| match Creation.certify? p q with
      | some c => .ok c
      | none => .error "the selected allocation, creation provider or recovery paths differ from shared_new"
  else none

structure Handler (p : Checked) (q : CheckedProc) where
  operation : Operation
  binding : Binding p q operation

def assess (p : Checked) (q : CheckedProc) : Option (Result (Handler p q)) :=
  (operation? (Identifier.short q.decl.sourceName)).map fun op =>
    match bind? p q op with
    | some proof => .ok ⟨op,proof⟩
    | none => .error "the selected provider, buffer transfer or retry paths differ from the shared-cell operation"

end Vive.Core.Reference.Library.SharedCell
