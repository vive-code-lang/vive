-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeSyntax
import Vive.Source.Delimited

/-! Named frame members use ordinary storage types. -/
namespace Vive.SourceSlots

structure Field where
  name : String
  type : Option String
  deriving Repr

def parse (token : String) : Result Field := do
  let raw :: suffix := Source.splitFields token ':' | throw "missing frame field"
  let name ← identifier raw
  if suffix.isEmpty then return ⟨name,none⟩
  let ty := ":".intercalate suffix
  let _ ← Core.TypeExpr.read ty
  return ⟨name,if ty == "vacant" then none else some ty⟩

end Vive.SourceSlots
