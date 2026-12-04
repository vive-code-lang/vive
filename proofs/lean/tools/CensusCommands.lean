-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits
import ViveProofs.Expressions.Packages.Capture
import ViveProofs.Scheduling.Manifest.Command
import ViveProofs.Scheduling.Lexical.Host.Guards.Linked

/-! Public package commands, from the editor's exact retained
    local documents and the dependency images it loaded. -/
namespace Census
open Vive.Core Vive.Compiler
open Vive.Compiler.Correspondence (packageCatalog)
open Vive.JsonOutput (Value encode object)
open ViveProofs.Expressions
open ViveProofs.Scheduling

namespace Commands

private def ns := "ViveProofs.Scheduling.Manifest."

private def unsupported (why : String) : Value :=
  object [("status",encode "unsupported"),("firstUnsupported",encode why)]

private def unavailable (claim why : String) : Value :=
  object [("status",encode "unavailable"),("theorem",encode (ns ++ claim)),("firstUnsupported",encode why),
    ("codec",object [("reader",encode (ns ++ "parse")),("error",encode why)]),
    ("response",encode "The command returns this diagnostic for every argument list and fuel"),
    ("assumptions",encode ([] : List String))]

private def codec (form : Manifest.Codec) : Value :=
  let inputs := form.inputs.map (fun (name,ty) => object [("name",encode name),("type",encode ty.spelling)])
  let outputs := form.outputs.toList.map (fun (name,rep) => object [("name",encode name),("representation",encode rep.ctype)])
  object [("reader",encode (ns ++ "parse")),("inputs",encode inputs),("outputs",encode outputs)]

private def report (p : Manifest.PackageInput t units) (admitted : Package.Admitted) (name : String) : Value := Id.run do
  match p.inspect name with
  | .error why => return unsupported why
  | .ok abi =>
    match Manifest.codec abi.source name with
    | .error why => return unavailable "Interface.unavailable" why
    | .ok form =>
      match Lexical.Host.Guards.emitted admitted name with
      | .error why => return unsupported why
      | .ok ranges =>
        match abi.verify ranges with
        | .error why => return unsupported why
        | .ok _ =>
          return object [("status",encode "proved"),("theorem",encode (ns ++ "Command.invoke_iff")),
            ("codec",codec form),("response",encode (ns ++ "evaluate")),("rangeCount",encode ranges.length),
            ("budget",encode (ns ++ "Command.cost")),("preparation",encode (ns ++ "Interface.error")),
            ("assumptions",encode ([] : List String)),("unrestricted",encode true)]

private def prepare (project : Option Vive.Editor.Project) (identity : String) (units : List Package.Unit) : Result (String → Value) := do
  let some project := project | throw "missing package project"
  let t ← Packages.Text.capture project identity
  let img ← project.images.getD identity (.error "missing package image")
  let some admitted := img.admitted | throw "missing package range declarations"
  match Manifest.setup t units with
  | .ok input => return report input admitted
  | .error why =>
    match Package.referenceProgram units with
    | .ok _ => throw why
    | .error err => return fun _ => unavailable "unlinked" err

def query (project : Option Vive.Editor.Project) (identity : String) (units : List Package.Unit) : String → Value :=
  match prepare project identity units with
  | .error why => fun _ => unsupported why
  | .ok verdict => verdict

end Commands

def sourceCommands (input : Vive.Editor.Edits.Program) (identity : String) : List (String × Value) := Id.run do
  let .package units sources := input.evidence | return []
  let catalog := packageCatalog sources input.checked units
  let verdict := Thunk.mk fun _ => Commands.query input.project? identity units
  let mut entries := #[]
  for q in input.checked.procs do
    let local_ := (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")
    unless local_ && !q.decl.isPrivate && q.decl.params.isEmpty && Typing.body q do continue
    let name := q.decl.name
    let .ok (some (.value row)) := catalog name | continue
    if row.adapter?.isSome then continue
    entries := entries.push (name,verdict.get name)
  if entries.isEmpty then return []
  return [("sourceCommand",object entries.toList)]

end Census
