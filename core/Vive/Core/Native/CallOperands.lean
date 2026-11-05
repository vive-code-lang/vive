import Vive.Core.Check.CallAccess
import Vive.Core.Parallel.Site
import Vive.Core.Native.Operands

/-! Render operands for ordinary and joined native calls. -/
namespace Vive.Core.Native

private def readOnlyBytes (parent : String) : String :=
  "(vv_bytes){ " ++ parent ++ ".data, " ++ parent ++ ".len }"

def Emitter.joinActuals (e : Emitter) (arm : Parallel.Arm) : Result (List String) := do
  let callee ← lookupProc e.graph arm.name
  let values := e.inputs[arm.name]?.getD []
  (arm.slots.zip callee.decl.args).zipIdx.mapM fun ((i, formal), j) => do
    let parent := e.place i
    if (← e.typeAt i).reborrowsAs formal.ty then
      return (if values.contains j then "" else "&") ++ readOnlyBytes parent
    return if values.contains j then parent else "&(" ++ parent ++ ")"

/-- Spell ordinary native arguments and their window checks in source order. -/
def Emitter.callActuals (e : Emitter) (name : String) (formals : List Slot) (args : List Nat)
    (windows : List CallWindow) : Result (Array String × Array String) := do
  let r := e.place
  let valueInputs := e.inputs[name]?.getD []
  let mut actuals : Array String := #[]
  let mut guards : Array String := #[]
  for ((i, formal), pos) in (args.zip formals).zipIdx do
    let parent := r i
    let address := if valueInputs.contains pos then "" else "&"
    if let some w := windows.find? (·.position == pos) then
      let (outside,child) := e.byteWindow formal.ty parent w.start w.count
      if w.needsBounds args windows then guards := guards.push outside
      actuals := actuals.push (address ++ child)
    else if (← e.typeAt i).reborrowsAs formal.ty then
      actuals := actuals.push (address ++ readOnlyBytes parent)
    else if formal.ty.isScalar && !valueInputs.contains pos && args.count i > 1 then
      -- Each read-only scalar actual gets a distinct C object at a restrict boundary.
      actuals := actuals.push ("&(" ++ e.layout.ctype formal.ty ++ "){ " ++ parent ++ " }")
    else actuals := actuals.push (address ++ parent)
  return (actuals, guards)

end Vive.Core.Native
