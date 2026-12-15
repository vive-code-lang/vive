-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Dependents

namespace Vive.Core

/-- Targets as written at every call instruction, including unreachable and
repeated sites. Method selection and reachability are separate analyses. -/
def CheckedProc.callTargets (q : CheckedProc) : List String :=
  (q.code.filterMap fun | .step (.call name ..) .. => some name | _ => none).toList

/-- Include the seeds and every caller that can reach them through these bodies. -/
def callerClosure (bodies : List CheckedProc) (seeds : List String) : Std.HashSet String :=
  if seeds.isEmpty then {} else
    Dependents.members (bodies.flatMap fun q => q.callTargets.map (q.decl.name, ·)) seeds

end Vive.Core
