-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Indexed aggregate fields in the emitted C grammar. Explicit
field names and array elements are separate selectors. -/
namespace Vive.C

def memberName (i : Nat) := "f" ++ toString i

def memberIndex? (name : String) : Option Nat := do
  let i ← (name.drop 1).toNat?
  guard (name == memberName i)
  return i

end Vive.C
