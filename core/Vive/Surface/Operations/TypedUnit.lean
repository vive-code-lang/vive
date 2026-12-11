-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Duties
import Vive.Surface.Body
import Vive.Surface.Export.Document

namespace Vive.Surface.Operations

def Unit.emit (u : Unit) (out : Export.Document) : Export.Document :=
  let file := if u.source.isEmpty then none else some u.source
  u.lines.foldl (fun d l => d.line l.text (some l.origin.toSite) file) out

/-- Materialize an authored private duty body with its two physical slots linked by
    the same origin as the checked terminal. Ordinary Surface control flow, provider
    calls and scalar results use the standard lowerer. -/
def emitDuty (m : CheckedModule) (plans : Std.HashMap String Provider.CallPlan)
    (catalog : Provider.Catalog) (path entry : String) (out : Export.Document) : Except String Export.Document := do
  let some fn := m.functions.find? (fun f => f.path == path && f.decl.name.text == entry)
    | failAt path {line := 1, column := 1} "S_OPERATION" "select a private one-view/one-duty body"
  let error_ := fun (msg : String) => s!"{path}:{fn.decl.name.line}:{fn.decl.name.column}: S_OPERATION: {msg}"
  let some sig := m.types.signatures[entry]? | throw <| error_ "select a private duty implementation"
  unless (dutyInputs m.types sig).isSome do throw <| error_ "select a private one-view/one-duty body"
  unless !fn.decl.isPublic && (fn.decl.value matches .function {body := .statements _,..}) do
    throw <| error_ "select a private one-view/one-duty body"
  let name := "surface_" ++ entry
  if name == "surface_export" || catalog.procedures.contains name then throw <| error_ "private unit name collides with a provider or reserved symbol"
  let layout := { defaultLayout m.types fn name true with checkedInputs := true }
  let ds ← lowerProcedureGroup path m.types fn layout {} plans
  return out.declarations ds

end Vive.Surface.Operations
