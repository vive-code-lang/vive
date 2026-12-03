-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Groups.Checker
import Vive.Core.Native.MappedC.Owners.Checker
import Vive.Compiler.Inspect
import Vive.Core.Reference.FrameOccupancy.Composition

/-! Evidence from the same issued worker unit. A single procedure
can track partially initialized extents. Called procedures pass
complete arrays and carry the source frame's ownership proof. -/
namespace Vive.Compiler.Rendered.Owners

open Core Native.MappedC
open Bodies (Context Inventory Key)
open Reference.FrameOccupancy

abbrev Frame (u : Inventory) (k : Key) := Composition.Certificate (Inspect.declarations u.graph) u.graph k.1 false

inductive Bundle (u : Inventory) (k : Key) where
  | single (proof : Core.Native.MappedC.Owners.Certificate u k)
  | group (proof : Core.Native.MappedC.Owners.Groups.Group u k) (frame : Frame u k)

def Bundle.root : Bundle u k → Context
  | .single p => p.root
  | .group p _ => p.root

theorem Bundle.selected (p : Bundle u k) : u.lookup k = some p.root := by
  cases p with
  | single c => exact c.selected
  | group c _ => exact c.selected

def Bundle.keys : Bundle u k → List Key
  | .single _ => [k]
  | .group p _ => p.keys

def Bundle.workers (p : Bundle u k) := p.keys.filterMap u.lookup

def Bundle.receipts? : Bundle u k → Option (Frame u k)
  | .single _ => (Composition.certify (Inspect.declarations u.graph) u.graph k.1).toOption
  | .group _ f => some f

def inspect (u : Inventory) (key : Key) : Result (Bundle u key) := do
  if let .ok p := Core.Native.MappedC.Owners.certify u key then return .single p
  let p ← Core.Native.MappedC.Owners.Groups.inspect u key
  let .ok f := Composition.certify (Inspect.declarations u.graph) u.graph key.1
    | throw "missing managed worker occupancy certificate"
  return .group p f

end Vive.Compiler.Rendered.Owners
