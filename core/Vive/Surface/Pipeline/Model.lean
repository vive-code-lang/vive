-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Surface.Provider.Plans

namespace Vive.Surface

/-- Resolved Source modules enter one elaboration and admission pipeline. Physical layouts
    are supplied afterwards, by a standalone export, framed definition or package boundary. -/
structure Pipeline where
  units : Array (String × ParsedModule)
  checked : CheckedModule
  providers : Provider.Plans
  ownership : Ownership.Plans
  deriving Inhabited

namespace Pipeline

/-- Share the admitted ownership decisions with both lowering routes. -/
def operandTemps (p : Pipeline) (name : String) : Ownership.OperandTemps :=
  (p.ownership.getD name {}).operands

abbrev Declarations := Std.HashMap String (Array Source.Declaration)

end Pipeline
end Vive.Surface
