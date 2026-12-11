-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Reference

/-- An ordinary call into the selected procedure must supply every argument. -/
def acceptsArity (q : CheckedProc) : Instr → Bool
  | .step (.call name _ args _) .. => name != q.decl.name || args.length == q.decl.args.length
  | _ => true

def incomingArity (p : Checked) (target : CheckedProc) :=
  p.procs.all fun proc => proc.code.all (acceptsArity target)

end Vive.Core.Reference
