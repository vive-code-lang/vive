-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Journal

/-! Certificate for the complete source-level shared editing cycle. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

structure Certificate (source : Program) (p : Checked) (q : CheckedProc) where
  methods : Linked p q
  proof : Verified source methods

def certify? (source : Program) (p : Checked) (q : CheckedProc) : Option (Certificate source p q) := do
  let methods ← link? p q
  return ⟨methods,← verify? source methods⟩

end Vive.Core.Reference.Library.SharedCell.Edit
