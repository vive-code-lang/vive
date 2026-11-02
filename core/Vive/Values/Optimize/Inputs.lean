-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.ByteInputs
import Vive.Values.ScalarInputs.Plan

namespace Vive.Values

/-- Formal positions whose word or descriptor survives the call on either exit. -/
abbrev InputPlan := Std.HashMap String (List Nat)

namespace InputPlan

def analyze (p : Checked) : InputPlan := Id.run do
  let mut plan := ByteInputs.index (ByteInputs.build p)
  for (name,words) in ScalarInputs.buildPlan p do
    unless words.isEmpty do plan := plan.insert name (words ++ plan.getD name [])
  return plan

def writes (plan : InputPlan) (name : String) (args : List Nat) : List Nat :=
  let retained := plan.getD name []
  if retained.isEmpty then args else
    args.zipIdx.filterMap fun (slot,i) => if retained.contains i then none else some slot

end InputPlan
end Vive.Values
