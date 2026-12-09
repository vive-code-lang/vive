-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Selection

/-! A source meaning in a fixed physical frame lowers back to the
    instructions, operands and edges used to construct that frame. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

theorem physical_code : (physical d xs cleanup occupancy).code = xs :=
  SSA.physical_frame xs _

end Vive.Compiler.Correspondence.Selection
