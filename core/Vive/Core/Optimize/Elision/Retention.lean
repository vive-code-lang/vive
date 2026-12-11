-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs
import Vive.Core.CallFrame.Model
import Vive.Core.Reference.Provider.Scheduled

namespace Vive.Core.InputPlan

def retains (inputs : InputPlan) (d : Proc) (i : Nat) : Instr → Bool
  | .step (.call name _ args _) .. => args.zipIdx.all fun (a,j) =>
      a != i || (inputs.getD name []).contains j
  | .step (.protocol (.recvWord _ dst)) .. | .step (.bank (.restore dst _)) ..
  | .step (.bank (.views dst _)) .. | .step (.bank (.copy dst ..)) .. => dst != i
  | .step (.bank .cleanup) .. => !(Reference.Provider.cleanup d).contains i
  | .step (.bank (.save ..)) .. => true
  | .step (.protocol _) .. | .step .choice .. => true
  | .step op .. => CallFrame.keeps {} i true op && CallFrame.keeps {} i false op
  | _ => true

def retention (p : Checked) (inputs : InputPlan) :=
  p.procs.all fun q => (inputs.getD q.decl.name []).all fun i => q.code.all (retains inputs q.decl i)

end Vive.Core.InputPlan
