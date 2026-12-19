-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest
import Vive.Surface.Package.Prepared
import Vive.Surface.Package.Implementations

namespace Vive.Surface.Package

/-- Resolve each claim against the declarations of its own module only. -/
def Inputs.bindBodies (i : Inputs) (files : Source.Files) (published : Prepared) :
    Result (Source.Files × Prepared) := do
  if i.interfaces.isEmpty then return (files,published)
  let mut frames := files.preparedFrames
  let mut names := files.names
  let mut frameImports := files.frameImports
  let mut internal : Std.HashMap String (Std.HashMap String Frame.Callable) := {}
  let mut pending : Std.HashMap String SharedHeaders := {}
  let mut signatures := published.signatures
  let mut origins := published.origins
  let mut hidden := published.hidden
  let texts := Std.HashMap.ofList files.texts
  for (owner,path) in i.interfaces do
    let (members,unit) ← declarations path texts[path]! (frames.getD path {})
    frames := frames.insert path unit
    pending := pending.insert owner members
    let symbols := i.symbols path
    for (n,h) in members do
      let d := h.declaration
      let (_,call) ← Frame.Callable.ofProcedure d.header d.procedure.get!
      let symbol := symbols.get n
      signatures := signatures.insert symbol call
      origins := origins.insert symbol (i.identity ++ "/" ++ owner)
      if d.isPrivate then
        hidden := hidden.insert symbol
        internal := internal.insert owner ((internal.getD owner {}).insert symbol call)
  for (path,_) in files.texts do
    let some owner := i.owners[path]? | continue
    let some members := pending[owner]? | continue
    if i.interfaces[owner]? == some path then continue
    if let some calls := internal[owner]? then
      let env := frameImports.getD path {}
      let shared := env.calls.shared.insertMany calls
      frameImports := frameImports.insert path {env with calls := {env.calls with shared}}
    let (members,unit,claimed) ← implementations path (frames.getD path {}) members
    let lexical := names.getD path {}
    let symbols := i.symbols path
    let ids := claimed.map fun n => (n,symbols.get n)
    let own := {lexical.own with procedures := lexical.own.procedures.insertMany ids}
    names := names.insert path {lexical with own}
    frames := frames.insert path unit
    pending := pending.insert owner members
  for (owner,members) in pending do
    for (n,h) in members do
      throw s!"{h.declaration.header.location}: {owner}.{n}: missing implementation"
  return ({files with preparedFrames := frames, names, frameImports},{published with signatures,origins,hidden})

/-- For an import like `a.b.c`, either `a` or `a.b` can be a dependency
    key. An absent competing module is a dependency of this resolution. -/
def Inputs.importUses (i : Inputs) (files : Source.Files) (dependencies : List (String × String)) :
    Result (List String) := do
  let aliases := Std.HashMap.ofList dependencies
  let mut used : Std.HashSet String := {}
  for (file,imports) in files.dependencies do
    for name in imports do
      let some owner := i.scope.names[name]? | continue
      if name.startsWith "std." && aliases[name]? != some owner then
        throw s!"{file}: '{name}' is reserved for the standard library. Rename the local module or dependency in vive.toml."
      if i.scope.modules[owner]!.package == i.identity then continue
      used := used.insert ("module/" ++ owner)
      let mut label := ""
      for part in name.splitOn "." do
        label := if label.isEmpty then part else label ++ "." ++ part
        let some key := aliases[label]? | continue
        -- An SDK selection already names one exact module.
        if key.contains '/' && label != name then continue
        let candidate := if key.contains '/' then key else key ++ "/" ++ name.drop (label.length + 1)
        if candidate == owner then continue
        if i.scope.modules.contains candidate then
          throw s!"{file}: ambiguous imported module '{name}' from {owner} and {candidate}. Rename one dependency in vive.toml."
        used := used.insert ("module/" ++ candidate)
  return used.toList

/-- Only source exports enter the client API. A reexport retains the
    identity of its definition, including across dependency diamonds. -/
def Inputs.publish (i : Inputs) (files : Source.Files) : Prepared := Id.run do
  let mut scope := i.scope
  let mut logical := []
  for (key,m) in i.scope.modules do
    if m.package != i.identity then continue
    let m := {m with exports := files.moduleExports[m.name]!}
    scope := {scope with modules := scope.modules.insert key m}
    -- C carriers keep the nominal's arguments. Only aliases that pass
    -- every parameter through in order can name those same carriers.
    let aliases := m.nominals.fold (init := []) fun acc _ symbol =>
      match files.publicCalls.typeScope.alias? symbol with
      | some (params, .named target args) =>
        if args == params.map .var then (symbol, Lean.toJson target) :: acc else acc
      | _ => acc
    let api := if aliases.isEmpty then m.publish else m.publish.setObjVal! "nominalAliases" (Lean.Json.mkObj aliases)
    logical := (key,api) :: logical
  let methods : Std.HashSet String := files.preparedFrames.fold (init := {}) fun out file f =>
    ((files.names.getD file {}).methodBindings f.scope.calls.methods).fold (fun acc _ target => acc.insert target) out
  return {scope,logical := Lean.Json.mkObj logical,uses := methods.toList.map ("proc/" ++ ·)}

end Vive.Surface.Package
