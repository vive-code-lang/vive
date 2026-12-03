-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Refinements
import Vive.Compiler.Opt.ProbeABI

namespace Vive.Compiler.Package
open Core Lean

def clientSignatures (image : Unit) :=
  image.members.filterMap fun m => m.signature.linkageOrigin.map fun _ =>
    (m.signature.name,toJson (clientSignature m.signature))

/-- The package driver stores this table in the admitted header
    and passes the selected row to Reference and native exports. -/
def entryRanges (clients : List (String × Json)) (rules : List CallContract) : Json :=
  let names := Std.HashSet.ofList (clients.map Prod.fst)
  Json.mkObj (rules.filterMap fun c =>
    let entry := c.ranges.filter (·.when == "entry")
    if !entry.isEmpty && names.contains c.name then some (c.name,toJson entry) else none)

/-- Package inputs arrive as raw carriers. The logical interface
    supplies the entry ranges before the worker is invoked. -/
def runReference (p : Checked) (root : String) (inputs : List String) (ranges : List WordContract)
    (fuel := 100000) : Result Lean.Json := do
  let abi ← Opt.ProbeABI.prepare p {root,inputs}
  let words := abi.arguments.toArray.map (·.word?)
  if ranges.any (!·.accepts words) then return abi.refused
  abi.reference p root fuel

def referenceProgram (units : List Unit) : Result Checked := do
  if let some m := (units.flatMap (·.members)).find? (·.body.isNone) then
    throw s!"Reference requires a checked body for {m.signature.name}"
  link units

def invokeReference (units : List Unit) (root : String) (inputs : List String) (ranges : List WordContract)
    (fuel := 100000) : Result Lean.Json := do
  runReference (← referenceProgram units) root inputs ranges fuel

end Vive.Compiler.Package
