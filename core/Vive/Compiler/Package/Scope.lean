-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Union
import Vive.Compiler.Package.Unit
import Vive.Compiler.Package.Codec.Template
import Vive.Surface.Package.Prepared

/-! The callable declarations and templates a package exposes to its clients. -/
namespace Vive.Compiler.Package
open Core Lean
open Surface.Package (Templates)

/-- Feed dependency declarations into the same signature scope as source files.
    Final package visibility includes the shared module interface's restrictions. -/
def dependencyCalls (deps : List Unit) : Result Surface.Frame.Callables := do
  let mut calls := {}
  for dep in deps do
    let publicNames := Std.HashSet.ofList (dep.members.filterMap fun m =>
      if m.signature.isPrivate then none else some m.signature.name)
    -- An exclusive-slice signature has only private physical workers.
    let publicNames := publicNames.insertMany (dep.slices.map (·.source.name))
    for file in dep.headers do
      for d in file.declarations do
        calls := calls.withType d
        let some p := d.procedure | continue
        let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
        if d.isPrivate || d.emptyValue?.isSome then calls := calls.hide name d.header
        else if publicNames.contains name then calls := calls.insert name c
  for dep in deps do
    let indirect := Std.HashSet.ofList (dep.members.filterMap fun m =>
      if m.signature.nativeLeaf matches some (.indirect _) then some m.signature.name else none)
    for (name,row) in dep.methods do
      let some c := calls.find? name | continue
      if c.frame.member.isNone then continue
      for (name,family) in row.families do
        let key := c.memberKey name
        let types := family.associated.map Core.Ty.spelling
        calls := {calls with associated := calls.associated.insert key (.ordered types family.params)}
      for (types,target) in row.targets do
        let key := c.memberKey types.head!.spelling
        calls := {calls with associated := calls.associated.insert key (.ordered (types.tail!.map Core.Ty.spelling) [] (indirect.contains target))}
  return calls

/-- Apply the same key and collision rules to imported and queried templates. -/
def readTemplates (items : Templates) : Result Templates := do
  let unique ← unionBy items Prod.fst toJson
  for (key,f) in unique do
    unless (Source.templateName? key f).isSome do
      throw s!"invalid package template key '{key}'"
  return unique

end Vive.Compiler.Package
