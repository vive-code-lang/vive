-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs
import Vive.Core.CallFrame

namespace Vive.Core.InputPlan

def retains (inputs : InputPlan) (i : Nat) : Instr → Bool
  | .step (.call name _ args _) .. => args.zipIdx.all fun (a,j) =>
      a != i || (inputs.getD name []).contains j
  | .step (.protocol (.recvWord _ d)) .. => d != i
  | .step (.protocol _) .. | .step .choice .. => true
  | .step op .. => CallFrame.keeps {} i true op && CallFrame.keeps {} i false op
  | _ => true

def retention (p : Checked) (inputs : InputPlan) :=
  p.procs.all fun q => (inputs.getD q.decl.name []).all fun i => q.code.all (retains inputs i)

end Vive.Core.InputPlan
