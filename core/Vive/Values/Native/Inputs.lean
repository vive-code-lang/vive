import Vive.Values.ByteInputs
import Vive.Values.ScalarInputs

namespace Vive.Values.Native

abbrev InputPlan := Std.HashMap String (List Nat)

/-- The private convention can copy retained byte descriptors and checked words.
    Literal callers seed word selection; every caller still passes its actual value. -/
def inputPlan (p : Checked) : InputPlan := Id.run do
  let mut plan := ByteInputs.index (ByteInputs.build p)
  for (name,i) in ScalarInputs.verifiedForwardings p (ScalarInputs.literalFormals p) do
    if let some proc := p.findProc? name then
      if proc.decl.foreignSymbol.isNone && (proc.decl.args[i]?).any (·.ty == .word) then
        plan := plan.insert name (i :: (plan[name]?).getD [])
  return plan

end Vive.Values.Native
