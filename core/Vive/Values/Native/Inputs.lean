import Vive.Values.ByteInputs
import Vive.Values.ScalarInputs.Plan

namespace Vive.Values.Native

abbrev InputPlan := Std.HashMap String (List Nat)

/-- Private workers can take a retained byte descriptor or word directly. -/
def inputPlan (p : Checked) : InputPlan := Id.run do
  let mut plan := ByteInputs.index (ByteInputs.build p)
  for (name,words) in ScalarInputs.buildPlan p do
    if !words.isEmpty && (p.findProc? name).any (·.decl.foreignSymbol.isNone) then
      plan := plan.insert name (words ++ (plan[name]?).getD [])
  return plan

end Vive.Values.Native
