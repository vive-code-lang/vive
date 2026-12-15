-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Schema
import Vive.Identifier

namespace Vive.HostView.C

/-- A path denotes an lvalue inside a borrowed C record. Its type and physical
    layout are resolved in the translation unit that defines the record. -/
inductive Access where
  | value | address | count (path : String) | array
  deriving Inhabited, Repr

structure Field where
  record : String
  member : String
  path : String
  access : Access := .value
  deriving Inhabited, Repr

structure Binding where
  headers : List String := []
  types : Std.HashMap String String := {}
  fields : Std.HashMap String (Std.HashMap String Field) := {}
  owners : Std.HashMap String (List String) := {}
  preserves : List String := []
  deriving Inhabited, Repr

def Binding.typeName? (binding : Binding) (record : String) : Option String :=
  binding.types[record]?

def Binding.field? (binding : Binding) (record member : String) : Option Field := do
  let fields ← binding.fields[record]?
  fields[member]?

private def memberPath (path : String) : Except String String := do
  unless Identifier.validPath path do
    throw s!"expected a C member path, got '{path}'"
  return path

private def Binding.clause (binding : Binding) : List String → Except String Binding
  | [] => return binding
  | ["include", header] => do
    unless header.all (fun c => c.isAlphanum || "_./-".contains c) do
      throw s!"invalid C header path '{header}'"
    return {binding with headers := header :: binding.headers}
  | ["preserves", name] => do
    unless Identifier.valid name do throw s!"invalid C symbol '{name}'"
    return {binding with preserves := name :: binding.preserves}
  | "borrow" :: record :: paths => do
    if paths.isEmpty then throw s!"expected borrowed storage paths for '{record}'"
    if binding.owners.contains record then throw s!"duplicate borrowed storage for '{record}'"
    return {binding with owners := binding.owners.insert record (← paths.mapM memberPath)}
  | "type" :: record :: types => do
    unless !types.isEmpty && types.all (Identifier.valid ·) do
      throw s!"expected a C type name for '{record}'"
    if binding.types.contains record then throw s!"duplicate C type for '{record}'"
    return {binding with types := binding.types.insert record (String.intercalate " " types)}
  | qualified :: path :: rest => do
    let some (record, member) := projectedField? qualified | throw s!"expected Record.field, got '{qualified}'"
    let fields := binding.fields[record]?.getD {}
    if fields.contains member then throw s!"duplicate C projection for '{qualified}'"
    let path ← memberPath path
    let access ← match rest with
      | [] => pure Access.value
      | ["address"] => pure .address
      | ["array"] => pure .array
      | ["count", n] => pure (.count (← memberPath n))
      | _ => throw s!"expected address, array or count MEMBER after '{path}'"
    let field := {record, member, path, access : Field}
    return {binding with fields := binding.fields.insert record (fields.insert member field)}
  | _ => throw "expected type, include, borrow, preserves or Record.field mapping"

def Binding.parse (text : String) : Except String Binding := do
  let mut binding : Binding := {}
  for (line, i) in (text.splitOn "\n").zipIdx do
    let words := ((line.splitOn "#").head!.split Char.isWhitespace).filter (!·.isEmpty)
    binding ← (binding.clause words).mapError fun e => s!"C host binding line {i+1}: {e}"
  return {binding with headers := binding.headers.reverse}

private def resolveKeys (keyOf : String → String) (rows : Std.HashMap String α) :
    Except String (Std.HashMap String α) := do
  let mut resolved : Std.HashMap String α := {}
  for (name,row) in rows do
    let key := keyOf name
    if resolved.contains key then throw s!"duplicate C mapping for '{name}'"
    resolved := resolved.insert key row
  return resolved

def Binding.resolve (b : Binding) (keyOf : String → String) : Except String Binding := do
  let mut fields : Std.HashMap String (Std.HashMap String Field) := {}
  for (name,items) in b.fields do
    let key := keyOf name
    let some previous := fields[key]? | fields := fields.insert key items; continue
    let mut row := previous
    for (member,field) in items do
      if row.contains member then throw s!"duplicate C projection for '{name}.{member}'"
      row := row.insert member field
    fields := fields.insert key row
  return {b with fields, types := ← resolveKeys keyOf b.types, owners := ← resolveKeys keyOf b.owners}

/-- A single mapping may serve multiple export roots. Check the entire logical
    schema reachable from this root, including types of nested slice elements. -/
def Binding.validate (binding : Binding) (schema : List Core.Record) : Except String Unit := do
  for r in schema do
    unless binding.types.contains r.name do throw s!"missing C type for host '{r.name}'"
    let fields := binding.fields[r.name]?.getD {}
    for f in r.fields do
      let key := r.name ++ "." ++ f.name
      let some m := fields[f.name]? | throw s!"missing C projection for '{key}'"
      if let some owners := binding.owners[r.name]? then
        let paths := match m.access with | .count n => [m.path, n] | _ => [m.path]
        for path in paths do
          unless owners.any (fun o => o == "self" || o == path || path.startsWith (o ++ ".")) do
            throw s!"'{key}' reads '{path}' outside the borrowed storage of '{r.name}'"
      match f.ty, m.access with
      | .host .text, .array | .host .text, .count _
      | .host (.slice _), .array | .host (.slice _), .count _
      | .host (.record _), .address | .host (.record _), .value
      | .word, .value | .boolean, .value => pure ()
      | .host .text, _ | .host (.slice _), _ => throw s!"'{key}' needs array or count MEMBER"
      | _, _ => throw s!"incompatible C projection for '{key}'"
    if fields.size > r.fields.length then
      for (k, _) in fields do
        unless r.fields.any (·.name == k) do throw s!"unknown host field '{r.name}.{k}'"

end Vive.HostView.C
