-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Binding
import Vive.Surface.Frame.Family.Pass

/-! Expand declarations and statement fragments before reading a file. -/
namespace Vive.Surface.Frame

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : TemplateScope := {})
    (codes : Codes := {}) (providers : Collection.Providers := {}) : Except String (Option Expansion) := do
  FamilyFragment.finish path (← FamilyPass.prepare path source imports codes providers)

end Vive.Surface.Frame
