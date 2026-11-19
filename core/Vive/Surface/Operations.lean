-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Elaborate
import Vive.Surface.Resident.Syntax
import Vive.Surface.Operations.Provider
import Vive.Surface.Operations.Projections

namespace Vive.Surface.Operations

/-- A module-level import named `core` shadows the injected provider namespace for
    ordinary forwardings. An authored continuation has its own standalone authority. -/
def selected (m : ParsedModule) : Bool := m.declarations.any fun decl =>
  match decl.value with
  | .function fn => match fn.body with
    | .operation .. => true
    | .forwarding t _ => t.text.startsWith "core." && !m.imports.any (·.alias.text == "core")
    | _ => false
  | _ => false

/-- A defining module alone may associate finalizerless types with their exact terminal.
    Run after whole-graph profile checks and before resolving ordinary imports. -/
def checkDutyImport (path : String) (m : ParsedModule) : Except String PUnit := do
  if let some d := m.declarations.find? (fun d => (d.value matches .resource none) &&
      !Resident.candidateRole m.declarations d) then
    failAt path d.name.toSite "S_OPERATION" "private incoming view and duty units cannot be imported"

def checkImport (path : String) (m : ParsedModule) : Except String PUnit := do
  unless selected m do return ⟨⟩
  for d in m.declarations do
    if let .function {body := .operation tokens,..} := d.value then
      discard <| parse path tokens
  failAt path m.name.toSite "S_OPERATION" "private Core operation units cannot be imported"

def checkModule (source : String) (m : ParsedModule) (provider : Option Provider.Catalog) (options : Options := {}) :
    Except String (Option Units) := do
  unless selected m do return none
  let mut parsed : Std.HashMap String Syntax := {}
  let mut body : Option Token := none
  for d in m.declarations do
    if let .function {body := .operation tokens,..} := d.value then
      parsed := parsed.insert d.name.text (← parse source tokens)
      body := body.orElse fun _ => some d.name
  let site := body.getD m.name
  let code := if body.isSome then "S_BODY_SCOPE" else "S_OPERATION"
  if !m.imports.isEmpty || (body.isSome && (m.declarations.size != 1 || m.declarations.any (·.isPublic))) then
    failAt source site.toSite code "a private operation body requires a standalone module without other declarations or imports"
  let some catalog := provider | failAt source site.toSite "S_LIBRARY" "private operations require a checked --core-library provider"
  let mut units := #[]
  let mut profile := Form.literal.profile
  let mut size := 0
  for d in m.declarations do
    let .function fn := d.value | failAt source d.name.toSite code "operation modules cannot declare local types"
    if d.isPublic then failAt source d.name.toSite code "operation declarations must be private"
    let op ← match fn.body with
      | .operation _ => pure (parsed.get! d.name.text)
      | .forwarding target bindings => do
        let values ← bindings.mapM fun (n,expr) => do
          let .literal pos v := expr | failAt source expr.site "S_OPERATION" "operation bindings require unsigned integer literals"
          if v > 4294967295 then failAt source pos "S_UNSUPPORTED" "operation literal exceeds the Surface numeric bound"
          pure (n,v.toUInt64)
        pure {name := d.name,target,literals := values,form := .literal}
      | _ => failAt source d.name.toSite code "operation modules contain only private provider forwardings"
    let unit ← elaborate source op (project catalog) catalog.procedures.contains
    size := size + unit.lines.size
    if size > 8192 then failAt source d.name.toSite "S_LIMIT" "operation module exceeds the generated instruction budget"
    let experimental := (op.form == .tree && options.nested) || (op.form == .lexical && options.lexical)
    profile := if !experimental then op.form.profile else if op.form == .tree then
      "experimental-private-nested-continuation" else "experimental-private-lexical-continuation"
    let mut meta := unit.metadata
    if experimental then
      meta := meta.mergeObj <| Lean.Json.mkObj [("experimental", true), ("admission", profile),
        ("source_form", if op.form == .lexical then "explicit-input lexical control" else "scoped-row")]
      if op.form == .lexical then meta := meta.setObjVal! "limits" "Private source experiment; no public admission, stored outcome, provider-behavior freshness or host grant."
    units := units.push {unit with metadata := meta}
  return some ⟨profile,units⟩

end Vive.Surface.Operations
