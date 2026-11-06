-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteInputs
import Vive.Core.ScalarInputs.Plan

namespace Vive.Core

/-- Formal positions whose word or descriptor survives the call on either exit. -/
abbrev InputPlan := Std.HashMap String (List Nat)

namespace InputPlan

def analyze (p : Checked) : InputPlan := Id.run do
  let mut plan := ByteInputs.index (ByteInputs.build p)
  for (name,words) in ScalarInputs.buildPlan p do
    unless words.isEmpty do plan := plan.insert name (words ++ plan.getD name [])
  for proc in p.procs do
    if let some (.linked worker) := proc.decl.nativeLeaf then
      plan := plan.insert proc.decl.name worker.retained
      continue
    let refs := proc.decl.args.zipIdx.filterMap fun (s,i) =>
      if s.sharedReferenceInput then some i else none
    unless refs.isEmpty do plan := plan.insert proc.decl.name (refs ++ plan.getD proc.decl.name [])
  return plan

def writes (plan : InputPlan) (name : String) (args : List Nat) : List Nat :=
  let retained := plan.getD name []
  if retained.isEmpty then args else
    args.zipIdx.filterMap fun (slot,i) => if retained.contains i then none else some slot

end InputPlan
end Vive.Core
