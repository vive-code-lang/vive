-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Catalog
import Vive.C.Objects.Managed.Choice
import Vive.C.Service.Body.Execution

namespace Vive.C.Objects.Managed
open Service.Body (Active Definitions World Passing Status)
namespace Worker

structure Start where
  types : Vive.C.Storage.Types
  out : Vive.C.Storage.Location
  active : Active

/-- Bind actual word inputs by value, and the caller's initially
    vacant result by address. Its lifetime begins before the worker
    activation and therefore survives the last return. -/
def start (defs : Definitions) (name : String) (xs : List UInt64) : Option Start := do
  let fn ← Service.Body.find? defs name
  let out ← fn.proc.params.getLast?
  guard (!fn.signed && out.pointer)
  let ptr ← Service.Body.Objects.automatic fn.types (Service.Body.storageType out.ty) 0 1
  let args := (xs.map fun x => Passing.value (.word x)) ++ [.address ptr]
  let active ← defs.bindArgs name {cells := #[none],life := #[1]} args none none {}
  return ⟨fn.types,ptr,active⟩

def held (w : World) := w.regions.foldl (fun total r => total+r.elim 0 Service.Body.Region.count) 0

private def sparse : String → Option Bool
  | "vv_buffer_init" => some false
  | "vv_slots_init" => some true
  | _ => none

/-- Resolve the size argument of the initialization test at the
    current C label, after the label's scope transition. The count
    operand is a side-effect-free scalar source. -/
def demand (a : Active) (attempt : Nat) : Option Demand := do
  let block ← a.toThread.fetch
  let current ← block.before.foldlM Service.Body.Prefix.run a
  let .structured op := block.last | none
  let [.branch (.invoke fn (.cons (.address (.name _)) (.cons count (.cons (.size _) .nil)))) _] := op.actions | none
  guard (count matches .literal .. | .name ..)
  let ctx := Service.Body.Objects.context true current.frame
  let (value,_) ← (ctx.val (Vive.C.Storage.evaluate ctx count)).runOne current.world
  return ⟨← sparse fn,← value.asNat,held current.world,attempt⟩

abbrev State := Status × Nat

def step (defs : Definitions) : State → Action State
  | (.active a,attempt) =>
    match Service.Body.step defs a with
    | .fixed v => .next (v.map (·,attempt))
    | .allocate none k =>
      match demand a attempt with
      | none => .next none
      | some d => ask d (fun ok => (k ok).map (·,d.after))
    | _ => .next none
  | _ => .next none

structure Final where
  code : Int
  world : World
  attempts : Nat

def done : State → Option Final
  | (.returned code _ world,n) => some ⟨code,world,n⟩
  | _ => none

def tree (defs : Definitions) (s : Start) (fuel : Nat) :=
  explore (step defs) done fuel (some (.active s.active,0))

def run (defs : Definitions) (s : Start) (permit : Permit) (fuel : Nat) :=
  follow (step defs) done permit fuel (some (.active s.active,0))

theorem attempts (s : Start) : (tree defs s fuel).pick permit = run defs s permit fuel :=
  follows _ _ _ _

/-- A call that returns within a finite certificate exhibits the same
    result at every larger C label budget. -/
theorem persists (h : run defs s permit fuel = some out) (more : fuel ≤ n) : run defs s permit n = some out :=
  continues h more

end Worker

end Vive.C.Objects.Managed
