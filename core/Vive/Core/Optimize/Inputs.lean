-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.ByteInputs
import Vive.Core.ScalarInputs.Rules
import Vive.Core.Optimize.CallIndex

namespace Vive.Core.InputPlan

def more (plan : InputPlan) (entry : String × List Nat) :=
  let (name,slots) := entry
  if slots.isEmpty then plan else plan.insert name (slots ++ plan.getD name [])

def boundary (plan : InputPlan) (p : CheckedProc) : InputPlan :=
  match p.decl.nativeLeaf with
  | some (.linked worker) => plan.insert p.decl.name worker.retained
  | _ =>
    let refs := Analysis.Indexed.filterMap p.decl.args fun i s => if s.sharedReferenceInput then some i else none
    more plan (p.decl.name,refs)

def analyze (p : Checked) : InputPlan :=
  let descriptors := ByteInputs.index (ByteInputs.build p)
  let retained := (ScalarInputs.buildPlan p).foldl more descriptors
  p.procs.foldl boundary retained

end Vive.Core.InputPlan
