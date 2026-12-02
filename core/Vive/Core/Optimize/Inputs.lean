-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteInputs
import Vive.Core.ScalarInputs.Plan

namespace Vive.Core

/-- Formal positions whose word or descriptor survives the call on either exit. -/
abbrev InputPlan := Std.HashMap String (List Nat)

namespace InputPlan

def more (plan : InputPlan) (entry : String × List Nat) :=
  let (name,slots) := entry
  if slots.isEmpty then plan else plan.insert name (slots ++ plan.getD name [])

def boundary (plan : InputPlan) (p : CheckedProc) : InputPlan :=
  match p.decl.nativeLeaf with
  | some (.linked worker) => plan.insert p.decl.name worker.retained
  | _ =>
    let refs := p.decl.args.zipIdx.filterMap fun (s,i) => if s.sharedReferenceInput then some i else none
    more plan (p.decl.name,refs)

def analyze (p : Checked) : InputPlan :=
  let descriptors := ByteInputs.index (ByteInputs.build p)
  let retained := (ScalarInputs.buildPlan p).foldl more descriptors
  p.procs.foldl boundary retained

def writes (plan : InputPlan) (name : String) (args : List Nat) : List Nat :=
  let retained := plan.getD name []
  if retained.isEmpty then args else
    args.zipIdx.filterMap fun (slot,i) => if retained.contains i then none else some slot

end InputPlan
end Vive.Core
