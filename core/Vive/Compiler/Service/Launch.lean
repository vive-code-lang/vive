-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Reference.State
import Vive.Runtime.Inputs

namespace Vive.Compiler.Service
open Core Reference
open Runtime.Service (RunOptions)

/-- Turn budget for the public Reference service and its parsed C comparison. -/
def Worker.fuel : Nat := 100000

namespace Launch

def args (q : CheckedProc) : Slots := Array.replicate q.decl.args.length none
def memory (p : Checked) : Memory := {regions := p.byteData.map ByteArray.mk}

def policy (cfg : RunOptions) (admit := true) : RunPolicy :=
  {maxElements := if cfg.allocation then ({} : RunPolicy).maxElements else 0,admitParallel := admit}

end Launch
end Vive.Compiler.Service
