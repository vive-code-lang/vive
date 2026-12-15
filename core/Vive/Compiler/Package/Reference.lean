-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import Vive.Compiler.HostCall.Typed

namespace Vive.Compiler.Package
open Core Lean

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

/-- Published body selectors in the archives supplied by the reader. -/
abbrev BodySelectors := List (String × String × String)

def referenceProgram (units : List Unit) (bytes : BytePayloads := {}) (selectors : BodySelectors := []) :
    Result Checked := do
  let unit ← coalesce units
  if let some m := unit.members.find? (·.body.isNone) then
    let d := m.signature
    let (owner,selector) := (selectors.lookup d.name).getD ("the declaring package", if d.isPrivate then d.name else "*")
    let quoted := selector.replace "'" "'\\''"
    throw <| s!"Reference requires a checked body for {d.sourceName} ({d.origin}). " ++
      s!"Repack {owner} with --body '{quoted}' and include the bodies it calls."
  bindByteData (← unit.link) bytes

def invokeReference (units : List Unit) (root : String) (inputs : List String)
    (fuel := 100000) (bytes : BytePayloads := {}) (names : String → Option String := fun _ => none)
    (selectors : BodySelectors := []) : Result Lean.Json := do
  let p ← referenceProgram units bytes selectors
  let host ← HostCall.prepareTyped p root
  let bound ← (Surface.Driver.inputArray inputs >>= fun vs => HostCall.bindTyped host vs names).mapError fun why =>
    s!"{host.proc.decl.location}: S_INPUT: {why}"
  HostCall.runTyped host bound fuel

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
  let native := CallPolicy.isolated.native p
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
