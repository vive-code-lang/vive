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
  let some (raw,ty) := Source.annotation? token
    | throw s!"frame field '{token}' needs a type. Use :vacant for an untyped slot."
  let name ← identifier raw
  if ty == "word" then return ⟨name,some "word"⟩
  if ty == "vacant" then return ⟨name,none⟩
  let _ ← Core.TypeExpr.read ty
  return ⟨name,some ty⟩

end Vive.SourceSlots
