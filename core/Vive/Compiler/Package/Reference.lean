-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import Vive.Compiler.Package.Codec.Declaration
import Vive.Compiler.Package.WordContract
import Vive.Compiler.HostCall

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
def runPrepared (p : Checked) (root : String) (abi : HostCall) (ranges : List WordContract)
    (fuel : Nat) : Result Lean.Json := do
  let words := abi.arguments.toArray.map (·.word?)
  if ranges.any (!·.accepts words) then return abi.refused
  abi.reference p root fuel

def runReference (p : Checked) (root : String) (inputs : List String) (ranges : List WordContract)
    (fuel := 100000) : Result Lean.Json := do
  runPrepared p root (← HostCall.prepare p root inputs) ranges fuel

abbrev BytePayloads := Std.HashMap String (Array UInt8)

def linkedByteNames (d : Proc) : List String :=
  d.locals.filterMap fun s => (s.byteLiteral.bind (·.linked)).map Prod.fst

/-- Give named, immutable storage ordinary literal backing before specialization.
    An unbound symbol must never be interpreted as an empty literal. -/
def bindByteData (p : Checked) (bytes : BytePayloads) : Result Checked := do
  unless p.procs.any usesBytes do return p
  let procs ← p.procs.mapM bindProc
  return ByteLiterals.intern {p with procs}
where
  usesBytes (q : CheckedProc) := q.decl.locals.any fun s => s.byteLiteral.any (·.linked.isSome)
  bindSlot (s : Slot) : Result Slot := do
    let some (name,size) := s.byteLiteral.bind (·.linked) | return s
    let some data := bytes[name]? | throw s!"missing bytes for '{name}'"
    unless data.size == size do throw s!"'{name}' requires {size} bytes, got {data.size}"
    return {s with byteSource := some (.literal {data})}
  bindProc (q : CheckedProc) : Result CheckedProc := do
    unless usesBytes q do return q
    let locals ← q.decl.locals.mapM bindSlot
    return {q with decl := {q.decl with locals}}

def referenceProgram (units : List Unit) (bytes : BytePayloads := {}) : Result Checked := do
  if let some m := (units.flatMap (·.members)).find? (·.body.isNone) then
    let d := m.signature
    let selector := if d.isPrivate then d.name else d.sourceName
    let quoted := selector.replace "'" "'\\''"
    throw <| s!"Reference requires a checked body for {d.sourceName} ({d.origin}). " ++
      s!"Repack the declaring package with --body '{quoted}' and include the bodies it calls."
  bindByteData (← link units) bytes

def invokeReference (units : List Unit) (root : String) (inputs : List String) (ranges : List WordContract)
    (fuel := 100000) (bytes : BytePayloads := {}) : Result Lean.Json := do
  runReference (← referenceProgram units bytes) root inputs ranges fuel

/-- Both dependency discovery and evaluation select the same concrete methods.
    Check isolation before Reference can decline an assembly provider. -/
def byteInitializer (units : List Unit) (root : String) : Result Checked := do
  let source ← link units
  let d := (← source.procedure root).decl
  d.checkHostEntry d.args
  let [dst] := d.args | throw "byte initializer requires one retained mutbytes argument"
  unless dst.ty == .mutbytes && dst.live && d.yes == [dst.name] && d.no == [dst.name] do
    throw "byte initializer requires one retained mutbytes argument"
  let p ← source.reachable root
  let native ← CallPolicy.isolated.native p
  for q in p.procs do
    let name := q.decl.sourceName
    if q.decl.nativeLeaf matches some (.linked _) then
      throw s!"byte initializer requires a checked body for '{name}'"
    if let some issue ← q.violation? .isolated native then
      throw s!"byte initializer reaches '{name}': {issue.reason}"
    if Parallel.hasGate q then throw s!"byte initializer reaches parallel dispatch in '{name}'"
    if Capabilities.usesSchedule q then throw s!"byte initializer reaches a scheduled operation in '{name}'"
    -- Raw access to an aligned object depends on its address and native byte order.
    if q.code.any (fun
        | .step (.object (.view _ _ _ _ opening)) .. => opening.mode != .same && opening.layout.alignment != 1
        | _ => false) then
      throw s!"byte initializer reaches a native object view in '{name}'"
  return p

def byteInitializerReads (units : List Unit) (root : String) : Result (List String) := do
  let p ← byteInitializer units root
  return (Std.HashSet.ofList (p.procs.flatMap (fun q => linkedByteNames q.decl))).toList

/-- Run on zeroed storage and publish its bytes only on normal success. -/
def evaluateBytes (units : List Unit) (root : String) (size fuel : Nat)
    (bytes : BytePayloads := {}) : Result ByteArray := do
  let p ← bindByteData (← byteInitializer units root) bytes
  let (report, regions) ← runHostObserved p root [.mutbytes ⟨Array.replicate size 0⟩] fuel
  if let some fault := report.fault then throw fault
  unless report.ok do throw "byte initializer refused"
  unless report.allocationsAttempted == 0 do throw "byte initializer depends on runtime allocation"
  let #[data] := regions | throw "expected one initialized byte region"
  return data

end Vive.Compiler.Package
