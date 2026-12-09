-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

namespace Vive.Core.SSA

/-- The array operand and its declared extent behind a checked length. -/
def Graph.arrayLength? (g : Graph) (typeAt : Nat → Ty) (v : Value) : Option (Binding × Nat) := do
  let .result pc _ true := v | none
  let .step (.len _ array) .. := g.sites[pc]!.instruction | none
  match typeAt array.home with
  | .array n _ | .ref (.array n _) => return (array,n)
  | _ => none

-- Walk the loan back toward its owner. The coordinate nearest the owner
-- identifies its row, even when several nested elements lead to the array.
private partial def selectedRow (g : Graph) (owner index value : Value) (matched := false) : Bool := Id.run do
  if value == owner then return matched
  let .result pc _ true := value | return false
  match g.sites[pc]!.instruction with
  | .step (.borrowCell _ parent key) .. =>
    return parent.input?.any (selectedRow g owner index · (key.value? == some index))
  | .step (.borrow _ parent path) .. =>
    return parent.input?.any (selectedRow g owner index · (matched && path.fieldsRev.isEmpty))
  | _ => return false

/-- A call passes a length read through its own indexed storage argument. -/
def Graph.passesIndexedLength (g : Graph) (typeAt : Nat → Ty) (pc storage key : Nat) : Bool := Id.run do
  let .step (.call _ _ args _) .. := g.sites[pc]!.instruction | return false
  let some owner := args[storage]?.bind Binding.input? | return false
  let some index := args[key]?.bind Binding.input? | return false
  for arg in args do
    if let some (array,_) := arg.input?.bind (g.arrayLength? typeAt) then
      if array.input?.any (selectedRow g owner index ·) then return true
  return false

end Vive.Core.SSA
