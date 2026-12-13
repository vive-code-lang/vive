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
    for (n,h) in members do
      let d := h.declaration
      let (_,call) ← Frame.Callable.ofProcedure d.header d.procedure.get!
      let symbol := i.symbol path n
      signatures := signatures.insert symbol call
      origins := origins.insert symbol (i.identity ++ "/" ++ owner)
      if d.isPrivate then
        hidden := hidden.insert symbol
        internal := internal.insert owner ((internal.getD owner {}).insert symbol call)
  for (path,src) in files.texts do
    let some owner := i.owners[path]? | continue
    let some members := pending[owner]? | continue
    if i.interfaces[owner]? == some path then continue
    if let some calls := internal[owner]? then
      let env := frameImports.getD path {}
      let shared := env.calls.shared.insertMany calls
      frameImports := frameImports.insert path {env with calls := {env.calls with shared}}
    let (members,unit,claimed) ← implementations path src (frames.getD path {}) members
    let lexical := names.getD path {}
    let ids := claimed.map fun n => (n,i.symbol path n)
    let own := {lexical.own with procedures := lexical.own.procedures.insertMany ids}
    names := names.insert path {lexical with own}
    frames := frames.insert path unit
    pending := pending.insert owner members
  for (owner,members) in pending do
    for (n,h) in members do
      throw s!"{h.declaration.header.location}: {owner}.{n}: missing implementation"
  return ({files with preparedFrames := frames, names, frameImports},{published with signatures,origins,hidden})

def fileMethods (files : Source.Files) (file : String) (src : Source.FrameSource) : Source.Symbols :=
  let own := src.scope.calls
  if own.methods.isEmpty then {} else
  let calls := (files.frameImports.getD file {}).calls.withLocals own
  own.methods.map fun _ (target,_) =>
    (files.names.getD file {}).symbol ((calls.memberTarget? target).getD target)

/-- Only source exports enter the client API. A reexport retains the
    identity of its definition, including across dependency diamonds. -/
def Inputs.publish (i : Inputs) (files : Source.Files) : Prepared := Id.run do
  let mut scope := i.scope
  let mut logical := []
  let mut origins := {}
  for (key,m) in i.scope.modules do
    if m.package != i.identity then continue
    let m := {m with exports := files.moduleExports[m.name]!}
    scope := {scope with modules := scope.modules.insert key m}
    logical := (key,m.publish) :: logical
    for (n,symbol) in m.core do
      if symbol == memberName i.identity m.name n then origins := origins.insert symbol key
  let mut used : Std.HashSet String := {}
  for (_,deps) in files.dependencies do
    for dep in deps do
      let some key := scope.names[dep]? | continue
      if scope.modules[key]!.package != i.identity then used := used.insert ("module/" ++ key)
  let methods := files.preparedFrames.fold (init := #[]) fun out file f =>
    (fileMethods files file f).fold (fun acc _ target => acc.push target) out
  return {scope,origins,logical := Lean.Json.mkObj logical,uses := used.toList,methods}

end Vive.Surface.Package
