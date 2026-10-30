import Vive.Values.Check.CallAccess
import Vive.Values.Parallel.Site
import Vive.Values.Native.Operands

/-! Render operands for ordinary and joined native calls. -/
namespace Vive.Values.Native

private def readOnlyBytes (parent : String) : String :=
  "(vv_bytes){ " ++ parent ++ ".data, " ++ parent ++ ".len }"

def Emitter.joinActuals (e : Emitter) (p : Checked) (arm : Parallel.Arm) : Result (List String) := do
  let callee ← lookupProc p arm.name
  let values := e.inputsByName[arm.name]?.getD []
  (arm.slots.zip callee.decl.args).zipIdx.mapM fun ((i, formal), j) => do
    let parent := e.place i
    if (← e.typeAt i).reborrowsAs formal.ty then
      return (if values.contains j then "" else "&") ++ readOnlyBytes parent
    return if values.contains j then parent else "&(" ++ parent ++ ")"

/-- Spell ordinary native arguments and their window checks in source order. -/
def Emitter.callActuals (e : Emitter) (name : String) (formals : List Slot) (args : List Nat)
    (windows : List CallWindow) : Result (Array String × Array String) := do
  let r := e.place
  let a := e.arg
  let valueInputs := e.inputsByName[name]?.getD []
  let mut actuals : Array String := #[]
  let mut guards : Array String := #[]
  for ((i, formal), pos) in (args.zip formals).zipIdx do
    let parent := r i
    let address := if valueInputs.contains pos then "" else "&"
    if let some w := windows.find? (·.position == pos) then
      let start := a w.start
      let count := a w.count
      if w.needsBounds args windows then
        let test := match w.start, w.count with
          | .lit 0, _ => s!"{count} > {parent}.len"
          | .reg _, .lit _ => s!"{parent}.len < {count} || {start} > {parent}.len - {count}"
          | _, _ => s!"{start} > {parent}.len || {count} > {parent}.len - {start}"
        guards := guards.push test
      -- Empty windows keep the parent's pointer, including null or an extent
      -- ending at UINTPTR_MAX. Only nonempty ranges form an interior address.
      let data := s!"({count} ? {parent}.data + (size_t){start} : {parent}.data)"
      actuals := actuals.push (address ++ "(" ++ e.layout.ctype formal.ty ++ "){ " ++ data ++ ", (size_t)" ++ count ++ " }")
    else if (← e.typeAt i).reborrowsAs formal.ty then
      actuals := actuals.push (address ++ readOnlyBytes parent)
    else if formal.ty.isScalar && !valueInputs.contains pos && args.count i > 1 then
      -- Each read-only scalar actual gets a distinct C object at a restrict boundary.
      actuals := actuals.push ("&(" ++ e.layout.ctype formal.ty ++ "){ " ++ parent ++ " }")
    else actuals := actuals.push (address ++ parent)
  return (actuals, guards)

end Vive.Values.Native
