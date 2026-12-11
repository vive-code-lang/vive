-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.Physical

/-! A source meaning in a fixed physical frame lowers back to the
    instructions, operands and edges used to construct that frame. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

/-- Represent already resolved instructions without asking the SSA builder
    to optimize them again. SSA.physical_frame gives the exact allocation. -/
def physical (d : Proc) (code : Array Instr) (cleanup : Cleanup)
    (occupancy : Array Occupancy) : CheckedProc :=
  {decl := d, graph := SSA.physical code, cleanup, occupancy}

theorem physical_code : (physical d xs cleanup occupancy).code = xs :=
  SSA.physical_frame xs _

end Vive.Compiler.Correspondence.Selection
