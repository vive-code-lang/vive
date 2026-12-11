-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Elaborate
import Vive.Surface.Operations.Syntax
import Vive.Surface.Operations.Provider
import Vive.Surface.Operations.Projections
import Vive.Surface.Provider.Errors

namespace Vive.Surface.Operations

/-- A module-level import named `core` shadows the injected provider namespace for
    ordinary forwardings. An authored continuation has its own standalone authority. -/
def selected? (m : ParsedModule) : Option Decl := m.declarations.find? fun decl =>
  match decl.value with
  | .function fn => match fn.body with
    | .operation .. => true
    | .forwarding t _ => t.text.startsWith "core." && !m.imports.any (·.alias.text == "core")
    | _ => false
  | _ => false

/-- Parse each authored body in source order. A module with a body
    can only be admitted if that body is its sole declaration. -/
def readBody (path : String) (first : Option (Token × Syntax)) (d : Decl) :
    Except String (Option (Token × Syntax)) := do
  if let .function {body := .operation tokens,..} := d.value then
    let op ← parse path tokens
    return first.orElse fun _ => some (d.name,op)
  return first

def checkImport (path : String) (m : ParsedModule) : Except String PUnit := do
  unless (selected? m).isSome do return ⟨⟩
  discard <| m.declarations.foldlM (readBody path) none
  failAt path m.name.toSite "S_OPERATION" "private Core operation units cannot be imported"

private def forwarding (source : String) (d : Decl) : Except String Syntax := do
  let .function fn := d.value | failAt source d.name.toSite "S_OPERATION" "operation modules cannot declare local types"
  if d.isPublic then failAt source d.name.toSite "S_OPERATION" "operation declarations must be private"
  let .forwarding target bindings := fn.body
    | failAt source d.name.toSite "S_OPERATION" "operation modules contain only private provider forwardings"
  let values ← bindings.mapM fun (n,expr) => do
    let .literal pos v := expr | failAt source expr.site "S_OPERATION" "operation bindings require unsigned integer literals"
    if v > 4294967295 then failAt source pos.toSite "S_UNSUPPORTED" "operation literal exceeds the Surface numeric bound"
    pure (n,v.toUInt64)
  return {name := d.name,target,literals := values,form := .literal}

def checkModule (source : String) (m : ParsedModule) (provider : Option Provider.Catalog) (options : Options := {}) :
    Except String (Option Units) := do
  let some first := selected? m | return none
  let body ← m.declarations.foldlM (readBody source) none
  let site := body.elim first.name Prod.fst
  let code := if body.isSome then "S_BODY_SCOPE" else "S_OPERATION"
  if !m.imports.isEmpty || (body.isSome && (m.declarations.size != 1 || m.declarations.any (·.isPublic))) then
    failAt source site.toSite code "a private operation body requires a standalone module without other declarations or imports"
  let some catalog := provider | Provider.required source site.toSite "private operations require a checked provider"
  let mut units := #[]
  let mut profile := Form.literal.profile
  for d in m.declarations do
    let op ← match body with
      | some (_,op) => pure op
      | none => forwarding source d
    let unit ← elaborate source op (project catalog) catalog.procedures.contains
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
