-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Core.Effects.Identity
import Vive.Core.ExclusiveSlices.Children

/-! Public contracts for the source procedures replaced by exclusive workers. -/
namespace Vive.Compiler.Package
open Core

/-- Exclusive children share slot zero. Private coordinates follow it, then
    the ordinary inputs and results in their original order. -/
private structure Prefix where
  children : Nat
  physical : Nat

private def Prefix.ordinary (p : Prefix) (i : Nat) := i - p.physical + p.children

private def Prefix.positions (p : Prefix) (xs : List Nat) :=
  (if xs.contains 0 then List.range p.children else []) ++
  ((xs.filter (· ≥ p.physical)).map p.ordinary)

private def Prefix.identity (p : Prefix) : Effects.Identity → Effects.Identity
  | .input i path => if i < p.physical then .unknown else .input (p.ordinary i) path
  | v => v

private def Prefix.flow (p : Prefix) (f : Effects.Flow) : Effects.Flow :=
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
  let children := (ExclusiveSlices.children d).length
  let p : Prefix := ⟨children,m.signature.args.length - (d.args.length - children)⟩
  let retained := p.positions m.retained
  let abi := {m.abi with
    retained, readOnly := p.positions m.abi.readOnly
    byteBankWrites := p.positions m.abi.byteBankWrites
    resourceFlow := m.abi.resourceFlow.map p.flow}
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
