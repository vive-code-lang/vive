-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Compiler.Package.Reference
import Vive.Compiler.Package.Codec.Source
import Vive.Identifier.Qualified
import Vive.Surface.Package.ABI
import Vive.Surface.Package.CheckedSources
import Vive.Surface.Package.Signature
import Vive.Surface.Driver.Values

namespace Vive.Compiler.Package
open scoped TreeCodec
open Core Lean

/-- The logical interfaces from the same admitted graph as the worker bodies. -/
structure ValueCall where
  identity : String
  entry : String
  logical : Json
  site : Option Source.Line := none
  deriving FromJson

private inductive CallTarget where
  | value (types : Surface.TypeEnv) (fn : Surface.Driver.ValueEntry) (layout : Surface.ProcedureLayout)
  | frame (symbol path : String) (site : Surface.Site)

private def ValueCall.resolve (r : ValueCall) : Result CallTarget := do
  let modules ← Surface.Package.signatureModules r.logical
  let scope := Surface.Package.signatureScope r.identity modules
  let missing := s!"{r.identity}:1:1: S_ENTRY: no public entry named '{r.entry}'. Use vive signature PROJECT to list qualified names."
  let some (qualifier,name) := Identifier.qualified r.entry | throw missing
  let some m := scope.modules[r.identity ++ "/" ++ qualifier]? | throw missing
  let path := (r.site.bind (·.file)).getD m.path
  let some f := m.members[name]? | do
    let some symbol := m.core[name]? | throw missing
    unless m.frameOnly name do throw missing
    let site := r.site.elim (Surface.Site.atPosition 1 1) fun s => Surface.Site.atPosition s.number s.column
    return .frame symbol path site
  discard <| Surface.Package.memberInfo? m (some r.entry) name f
  let types := (← Surface.Package.ImportedTypes.load scope).env
  let abi ← Surface.Package.memberABI types m f
  let ty := types.signatures[abi.layout.name]!
  let site := r.site.elim f.name fun h => {f.name with line := h.number, column := h.column}
  let fn : Surface.Driver.ValueEntry := ⟨path, {site with text := r.entry}, ty.params,ty.result⟩
  fn.checkHost types r.entry
  return .value types fn abi.layout

/-- Split exits can share physical homes and use them in different orders.
    Read the active payload by position even if the implementation renamed it. -/
private def returnedValue (layout : Surface.ProcedureLayout) (ok : Bool)
    (slots : Reference.Slots) (report : RunReport) : Result (Bool × Array Int) := do
  let some exits := layout.exits |
    return (ok,report.outputs.toArray.map fun (_,n) => Int.ofNat n.toNat)
  let edge := (exits.find? (·.success == ok)).get!
  let positions := Analysis.Indexed.positions layout.frame.formals (·.name)
  let payload ← edge.payload.mapM fun name => do
    let word ← Reference.readInteger slots (.reg (positions.get! name))
    return Int.ofNat word.toNat
  return (true,#[Int.ofNat edge.tag] ++ payload)

def ValueCall.invoke (r : ValueCall) (units : List Unit) (inputs : List String)
    (ranges : List WordContract) (bytes : BytePayloads := {}) (fuel := 100000) : Result Json := do
  match ← r.resolve with
  | .frame root path site =>
    let args ← Surface.Driver.inputResult path site (Surface.Driver.inputArray inputs)
    let p ← referenceProgram units bytes
    let abi ← Surface.Driver.inputResult path site (HostCall.prepare p root (args.toList.map Surface.Driver.frameInputText))
    return Surface.Driver.frameObservation (← runPrepared p root abi ranges fuel)
  | .value types fn layout =>
    let values ← fn.bind types (← Surface.Driver.inputResult fn.path fn.name.toSite (Surface.Driver.inputArray inputs))
    let entry ← prepareHostEntry (← referenceProgram units bytes) layout.name
    let live := entry.proc.decl.args.filter (·.live)
    let args ← Surface.Driver.inputResult fn.path fn.name.toSite <|
      (live.zip values).mapM fun (s,value) => Surface.Driver.InputLane.prepare s value
    let words := args.toArray.map (·.word?)
    if ranges.any (!·.accepts words) then
      return ← fn.observe types ⟨false,#[],HostCall.initialRegions args⟩
    let (slots,initial) ← entry.bind (args.map (·.input))
    let (stop,mem) ← entry.invoke slots {} fuel initial
    match stop with
    | .fault reason => throw reason
    | .returned ok returned =>
      let (report,regions) ← entry.report stop mem
      let (ok,words) ← returnedValue layout ok returned report
      fn.observe types ⟨ok,words,HostCall.mutableRegions args regions⟩

end Vive.Compiler.Package
