-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Duties
import Vive.Surface.Body
import Vive.Surface.Export

namespace Vive.Surface.Operations

/-- Materialize an authored private duty body with its two physical slots linked by
    the same origin as the checked terminal. Ordinary Surface control flow, provider
    calls and scalar results use the standard lowerer. -/
def emitDuty (m : CheckedModule) (plans : Std.HashMap String Provider.CallPlan)
    (catalog : Provider.Catalog) (path entry importPath : String) : Except String (String × Array Lean.Json) := do
  let some fn := m.functions.find? (·.decl.name.text == entry)
    | failAt path {line := 1, column := 1} "S_OPERATION" "select a private one-view/one-duty body"
  let error_ := fun (msg : String) => s!"{path}:{fn.decl.name.line}:{fn.decl.name.column}: S_OPERATION: {msg}"
  let some sig := m.types.signatures[entry]? | throw <| error_ "select a private duty implementation"
  let some roles := dutyInputs m.types sig | throw <| error_ "select a private one-view/one-duty body"
  unless !fn.decl.isPublic && (fn.decl.value matches .function {body := .statements _,..}) do
    throw <| error_ "select a private one-view/one-duty body"
  let name := "surface_" ++ entry
  if name == "surface_export" || catalog.procedures.contains name then throw <| error_ "private unit name collides with a provider or reserved symbol"
  let mut layout := defaultLayout m.types fn name true
  let inputs := fn.params.map fun (n,_) => #[if n == roles.root then "root" else "duty"]
  let byInput := Std.HashMap.ofList (fn.params.toList.zip layout.inputs.toList |>.map fun ((n,_),slots) => (slots[0]!,if n == roles.root then "root" else "duty"))
  let rename := fun n => byInput[n]?.getD n
  let formals := layout.frame.entry.map fun field => match field with
    | .slot f =>
      let n := rename f.name
      .slot {f with name := n, type := if n == "duty" then f.type.map (· ++ "@root") else f.type}
    | _ => field
  let frame := layout.frame
  layout := {layout with
    frame := {frame with entry := formals, ok := {frame.ok with fields := frame.ok.fields.map rename},
                         err := {frame.err with fields := frame.err.fields.map rename}}
    inputs
    checkedInputs := true}
  let ds ← lowerProcedureGroup path m.types fn layout {} plans
  let product := Export.render name ds
  let mappings := product.mapping.map fun row =>
    match row.getObjValAs? Nat "core_line" with
    | .ok n => row.setObjVal! "core_line" (Lean.toJson (n+2))
    | _ => row
  return ("import " ++ importPath ++ "\n\n" ++ product.text,mappings)

end Vive.Surface.Operations
