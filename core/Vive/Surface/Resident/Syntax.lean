-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface.Resident

/-- An explicit acquisition can lend a role from one finalized parent
    declared in the same module. The catalog still has to certify the loan. -/
private def acquisition? (parents : Std.HashSet String) (fn : FunctionDecl) : Option String := do
  guard (fn.typeParameters.isEmpty && fn.effects.isNone && (fn.body matches .provider ..))
  let some (.result good _) := fn.result | none
  let #[parent] := fn.params.filter (·.mode == .view) | none
  let some (.named name) := parent.type | none
  guard (parents.contains name.text)
  guard (fn.params.all fun p => p.type.isSome && (p.mode == .value || p.mode == .view))
  return good.text

/-- Match raw roles to candidate acquisitions once for this resolved module. -/
def candidates (decls : Array Decl) : Std.HashSet String := Id.run do
  let mut raw : Std.HashSet String := {}
  let mut parents : Std.HashSet String := {}
  for d in decls do
    match d.value with
    | .resource none => raw := raw.insert d.name.text
    | .resource (some _) => parents := parents.insert d.name.text
    | _ => pure ()
  if raw.isEmpty || parents.isEmpty then return {}
  let mut found : Std.HashSet String := {}
  for d in decls do
    let .function fn := d.value | continue
    let some name := acquisition? parents fn | continue
    if raw.contains name then found := found.insert name
  return found

end Vive.Surface.Resident
