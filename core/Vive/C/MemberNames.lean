-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Generated names and indexed fields in the emitted C grammar. Explicit
field names and array elements are separate selectors. -/
namespace Vive.C

def memberName (i : Nat) := "f" ++ toString i

def memberIndex? (name : String) : Option Nat := do
  let i ← (name.drop 1).toNat?
  guard (name == memberName i)
  return i

/-- Return the unqualified spelling for classifying a private C name.
    Declarations and references still use the complete identifier. -/
def unscoped (name : String) : String :=
  if name.startsWith "vv_local_" then base "vv_"
  else if name.startsWith "vv_rt_local_" then base "vv_rt_"
  else name
where
  base (root : String) : String := Id.run do
    let tail := name.drop (root.length + "local_".length)
    let digits := tail.takeWhile Char.isDigit
    let some n := digits.toNat? | return name
    let start := tail.drop digits.length
    let rest := start.drop (n+1)
    if start.startsWith "_" && rest.startsWith "_" then return root ++ rest.drop 1
    return name

end Vive.C
