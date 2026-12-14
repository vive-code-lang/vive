-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Union
import Vive.Compiler.Package.Slices
import Vive.Compiler.Package.Codec.Template
import Vive.Surface.Package.Prepared
import Vive.Source.FrameMarkers

/-! The callable declarations and templates a package exposes to its clients. -/
namespace Vive.Compiler.Package
open Core Lean
open Surface.Package (Templates)

abbrev PrivateNames := Std.HashMap (String × String) String

/-- A slice adapter shares its source label with the original handler.
    Template calls need the authored signature before choosing an adapter. -/
def Unit.templateMembers (u : Unit) : List Member :=
  let private_ := u.slices.filter (·.source.isPrivate)
  if private_.isEmpty then u.members else u.members ++ sliceMembers private_ u.members

/-- Recover each private worker's final linker identity by its source
    label and its pre-link name. -/
def privateNames (members : List Member) : PrivateNames :=
  members.foldl (init := {}) fun names member =>
    let p := member.signature
    if p.isPrivate then names.insert (p.origin,p.sourceName) p.name else names

/-- Resolve private helpers to the same identities used by the checked
    bodies. A source alias still selects its declaring file's worker. -/
def linkedTemplates (scopes : Surface.Package.TemplateBindings) (members : List Member) :
    Surface.Package.TemplateBindings := Id.run do
  if scopes.isEmpty then return scopes
  let ids := privateNames members
  if ids.isEmpty then return scopes
  return scopes.map fun (file,s) =>
    let link := fun (names : Source.Symbols) => names.map fun _ n => ids.getD (file,n) n
    (file,{s with procedures := link s.procedures, methods := link s.methods,
                  inherent := s.inherent.map fun _ methods => link methods})

/-- Feed dependency declarations into the same signature scope as source files.
    Final package visibility includes the shared module interface's restrictions. -/
def dependencyCalls (deps : List Unit) (hasTemplates : Bool := false) : Result Surface.Frame.Callables := do
  let mut calls : Surface.Frame.Callables := {}
  for dep in deps do
    let ids : PrivateNames := if hasTemplates || !dep.methods.isEmpty then privateNames dep.templateMembers else {}
    let publicNames := Std.HashSet.ofList (dep.members.filterMap fun m =>
      if m.signature.isPrivate then none else some m.signature.name)
    -- An exclusive-slice signature has only private physical workers.
    let publicNames := publicNames.insertMany (dep.slices.filterMap fun s =>
      if s.source.isPrivate then none else some s.source.name)
    for file in dep.headers do
      let frames := Std.HashMap.ofList file.frameNames
      for d in file.declarations do
        calls := calls.withType d
        if hasTemplates && d.isPrivate then
          if let "table" :: n :: _ := d.words then
            calls := {calls with tables.privateOrigins := calls.tables.privateOrigins.insert n (file.file.getD "")}
        let some p := d.procedure | continue
        let (name,c) ← Surface.Frame.Callable.ofProcedure d.header {p with frame := p.frame.bindFrames frames}
        if publicNames.contains name && !d.isPrivate && d.emptyValue?.isNone then
          calls := calls.insert name c
        else
          calls := calls.hide name d.header
          if !hasTemplates && c.frame.member.isNone then continue
          let id := (file.file.getD "",d.sourceName?.getD name)
          if let some target := ids[id]? then
            calls := {calls with privateCalls := calls.privateCalls.insert target c}
  for dep in deps do
    let indirect := Std.HashSet.ofList (dep.members.filterMap fun m =>
      if m.signature.nativeLeaf matches some (.indirect _) then some m.signature.name else none)
    for (name,row) in dep.methods do
      let some c := calls.find? name <|> calls.privateCalls[name]? | continue
      if c.frame.member.isNone then continue
      for (name,family) in row.families do
        let key := c.memberKey name
        let types := family.associated.map Core.Ty.spelling
        calls := {calls with associated := calls.associated.insert key ⟨types,family.params,false⟩}
      for (types,target) in row.targets do
        let key := c.memberKey types.head!.spelling
        let bound := indirect.contains target
        let methods := if bound then [(c.frame.member.get!.name,Source.Targets.bound name)] else []
        let args := types.tail!.map Core.Ty.spelling
        calls := {calls with associated := calls.associated.insert key {args,bound} methods}
  return calls

/-- Apply the same key and collision rules to imported and queried templates. -/
def readTemplates (items : Templates) : Result Templates := do
  let unique ← unionBy items Prod.fst toJson
  for (key,f) in unique do
    unless (Source.templateName? key f).isSome do
      throw s!"invalid package template key '{key}'"
  return unique

end Vive.Compiler.Package
