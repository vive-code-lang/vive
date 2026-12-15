-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs
import Vive.Core.ScalarInputs.Forwarding
import Vive.Core.Reference.Provider.Scheduled

namespace Vive.Core.InputPlan

/-- Inspect all retained positions in a worker at once. A projected
    actual still needs the corresponding callee's retention claim. -/
def retains (inputs : InputPlan) (d : Proc) (selected : Nat → Bool) : Instr → Bool
  | .step (.call name _ args _) .. =>
    Analysis.withMembers args.length (inputs.getD name []) fun kept =>
      Analysis.Indexed.all args fun j a => !selected a || kept j
  | .step (.protocol (.recvWord _ dst)) .. | .step (.bank (.restore dst _)) ..
  | .step (.bank (.views dst _)) .. | .step (.bank (.copy dst ..)) .. => !selected dst
  | .step (.bank .cleanup) .. => !(Reference.Provider.cleanup d).any selected
  | .step (.bank (.save ..)) .. => true
  | .step (.protocol _) .. | .step .choice .. => true
  | .step op .. => (ScalarInputs.clobbers true op).any (!·.any selected)
  | _ => true

def retention (p : Checked) (inputs : InputPlan) :=
  p.procs.all fun q =>
    let ids := inputs.getD q.decl.name []
    ids.isEmpty || Analysis.withMembers ids.length ids fun pick => q.code.all (retains inputs q.decl pick)

end Vive.Core.InputPlan
