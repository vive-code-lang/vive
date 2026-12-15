-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Core.Effects.Identity
import Vive.Core.ExclusiveSlices.Children
import Vive.Core.SourceScope

/-! Public contracts for the source procedures replaced by exclusive workers. -/
namespace Vive.Compiler.Package
open Core

open ExclusiveSlices (Prefix)

/-- Public adapters carry their source declaration. Private method workers
    keep the child names and original formals after the coordinate prefix. -/
def childFrames (slices : List SliceInterface) (members : List Member) :
    Std.HashMap String (Proc × Prefix) := Id.run do
  let sources := Std.HashMap.ofList <| slices.flatMap fun s => s.entries.map fun (_,n) => (n,s.source)
  let mut frames := {}
  for m in members do
    let d := m.signature
    if let some source := sources[d.name]? then
      frames := frames.insert d.name (source,Prefix.forWorker source d.args.length)
    else if !d.childWindows.isEmpty then
      let children := ExclusiveSlices.namedChildren d
      if children.isEmpty then continue
      let width := 1 + 2*children.length
      let source := ProcedureScope.assignName {} .archive
        {d with name := d.sourceName, args := children ++ d.args.drop width} 0
      frames := frames.insert d.name (source,⟨children.length,width⟩)
  return frames

private def sourceFlow (p : Prefix) (f : Effects.Flow) : Effects.Flow :=
  let event := fun e : Effects.Event =>
    {e with resource := p.identity e.resource, mode := p.identity e.mode}
  let output := fun xs : Array Effects.Value =>
    let children := (List.range p.children).toArray.map fun i => Effects.one (.input i [])
    children ++ (xs.extract p.physical xs.size).map (·.map fun (path,v) => (path,p.identity v))
  {yes := f.yes.map output, no := f.no.map output, effects := f.effects.map event,
   waits := f.waits.map (Effects.Node.rename event id)}

/-- Projections support queries and promises. Executable code and optimizer
    summaries belong to the original physical worker. -/
def sliceMember (d : Proc) (m : Member) : Member :=
  let p := Prefix.forWorker d m.signature.args.length
  let retained := p.positions m.retained
  let abi := {m.abi with
    retained, readOnly := p.positions m.abi.readOnly
    ownerReads := m.abi.ownerReads.flatMap fun r => (p.positions [r.position]).map fun i => {r with position := i}
    conditionalReads? := m.abi.conditionalReads?.map (·.flatMap (projectRead p.positions))
    byteBankWrites := p.positions m.abi.byteBankWrites
    resourceFlow := m.abi.resourceFlow.map (sourceFlow p)}
  {m with signature := d, retained, abi, body := none, effects := none, calls := []}

/-- Selection can supply just the principal worker for the requested name.
    Pair adapters check bounds before entry into this worker. -/
def sliceMembers (slices : List SliceInterface) (members : List Member) : List Member :=
  if slices.isEmpty then [] else
    let byName := Analysis.toMap members fun m => (m.signature.name,m)
    slices.filterMap fun s => do
      let name ← s.entries.lookup ""
      return sliceMember s.source (← byName[name]?)

end Vive.Compiler.Package
