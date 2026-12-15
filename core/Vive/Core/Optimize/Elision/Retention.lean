-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs
import Vive.Core.CallFrame.Model
import Vive.Core.Reference.Provider.Scheduled

namespace Vive.Core.InputPlan

/-- Each callee position reached by a retained input must itself be retained. -/
def retains (inputs : InputPlan) (d : Proc) (ids : List Nat) : Instr → Bool
  | .step (.call name _ args _) .. =>
    Analysis.withMembers args.length ids fun live =>
      Analysis.withMembers args.length (inputs.getD name []) fun child =>
        Analysis.Indexed.all args fun j i => !live i || child j
  | .step (.protocol (.recvWord _ dst)) .. | .step (.bank (.restore dst _)) ..
  | .step (.bank (.views dst _)) .. | .step (.bank (.copy dst ..)) .. => ids.all (dst != ·)
  | .step (.bank .cleanup) .. =>
    Analysis.withMembers ids.length (Reference.Provider.cleanup d) fun cleared => ids.all (!cleared ·)
  | .step (.bank (.save ..)) .. => true
  | .step (.protocol _) .. | .step .choice .. => true
  | .step op .. => ids.all fun i => CallFrame.keeps {} i true op && CallFrame.keeps {} i false op
  | _ => true

def retention (p : Checked) (inputs : InputPlan) :=
  p.procs.all fun q =>
    let ids := inputs.getD q.decl.name []
    ids.isEmpty || q.code.all (retains inputs q.decl ids)

end Vive.Core.InputPlan
