import Vive.Values.Instantiation
import Vive.Values.Parallel.Site

namespace Vive.Values

/-- Every reachable, concrete helper must operate only on words. This excludes
    owned allocation, external memory, and mutation of data outside the call.
    The specialization check has already ruled out an expanding recursion. -/
def checkTableInitializer (p : Checked) (root : CheckedProc) (count : Nat) : Result Unit := do
  TableSpec.checkCount count
  let d := root.decl
  let [x] := d.args | throw "tabulate requires one in-place word argument"
  unless d.params.isEmpty && x.ty == .word && x.live && d.yes == [x.name] && d.no == [x.name] do
    throw "tabulate requires a non-generic in-place word kept live on both exits"
  discard <| (ProcInstance.mk d.name []).reachableFrom fun inst => do
    let ⟨name, types⟩ := inst
    let some proc := p.procs.find? (·.decl.name == name) | throw s!"unknown value procedure '{name}'"
    if proc.decl.foreignSymbol.isSome then
      throw s!"tabulate cannot evaluate trusted foreign leaf '{name}'"
    let bindings := proc.decl.params.zip types
    for slot in proc.decl.slots do
      let ty := slot.ty.subst bindings
      unless ty == .word do
        throw s!"tabulate reaches '{name}' with non-word slot '{slot.name}': {ty.spelling}"
    if Parallel.hasGate proc then
      if (← proc.reachable).any (fun | (.step .joinStart .., _) => true | _ => false) then
        throw s!"tabulate cannot evaluate runtime parallel dispatch in '{name}'"
    -- Later source calls have diagnostic priority when multiple helpers are impure.
    return (← p.selectCallees (← proc.calleesAt bindings)).reverse

def checkTables (p : Checked) : Result Unit := do
  for proc in p.procs do
    if let some spec := proc.decl.tabulate then
      let loc := if spec.location.isEmpty then proc.decl.location else spec.location
      let name := if spec.sourceName.isEmpty then proc.decl.name else spec.sourceName
      (checkTableInitializer p proc spec.count).mapError (fun e => s!"{loc}: table '{name}': {e}")

end Vive.Values
