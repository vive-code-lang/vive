-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Loops

/-- An event whose order another observer can distinguish. Payload accesses
    have separate dependence tests, which can admit a different schedule. -/
inductive Barrier where
  | external | allocation | release | ownership | fpEnvironment | fault | divergence
  deriving BEq, Inhabited, Repr

def Barrier.describe : Barrier → String
  | .external => "an external operation may observe or replace the backing allocation"
  | .allocation => "allocation can change storage and may refuse"
  | .release => "storage can be released"
  | .ownership => "ownership can change"
  | .fpEnvironment => "arithmetic observes the floating-point environment"
  | .fault => "an operation can fault before later effects"
  | .divergence => "an operation may never return"

private def barrier? (row : EffectTransfer) : Option Barrier :=
  if row.during.external then some .external
  else if row.during.release then some .release
  else if row.during.allocation then some .allocation
  else if row.during.ownership then some .ownership
  else if row.during.fpEnvironment then some .fpEnvironment
  else if row.mayFault then some .fault
  else if row.mayDiverge then some .divergence
  else none

structure RegionEffects where
  /-- All effects, including the prefix of a fault or nonreturning call. -/
  footprint : Footprint := {}
  /-- Effects on edges whose next instruction is still inside this region. -/
  continuing : Footprint := {}
  /-- First observable site in source order. -/
  barrier : Option (Nat × Barrier) := none
  deriving Inhabited, Repr

def RegionEffects.stableExtent (e : RegionEffects) (slot : Nat) :=
  e.continuing.stableExtent slot

private def first (a b : Option (Nat × Barrier)) := match a,b with
  | some x, some y => if x.1 ≤ y.1 then a else b
  | some _, _ => a
  | _, _ => b

private def RegionEffects.join (a b : RegionEffects) : RegionEffects :=
  ⟨a.footprint.join b.footprint, a.continuing.join b.continuing, first a.barrier b.barrier⟩

/-- Charge each site to its innermost loop, and each ordinary edge to the
    innermost loop containing both endpoints. Only edges crossing boundaries
    need to walk up the forest. The final child-first fold shares the results
    across all variations of a loop without constructing member lists. -/
private def collect (plan : EffectPlan) (p : CheckedProc) (info : Info p) : Array RegionEffects := Id.run do
  let cursor := plan.atProc p
  let owners := info.directOwners
  let parents := info.regions.map fun r => (r.parent.map (owners[·]!)).getD info.regions.size
  let mut table := Array.replicate info.regions.size ({} : RegionEffects)
  for h : pc in [:owners.size] do
    let i := owners[pc]
    if i ≥ table.size then continue
    let row := cursor.instruction p.code[pc]!
    let witness := (barrier? row).map (pc,·)
    table := table.modify i fun r =>
      {r with footprint := r.footprint.join row.during, barrier := first r.barrier witness}
    for (next,footprint) in row.next do
      let mut owner := i
      while owner < table.size do
        if info.regions[owner]!.contains next then
          table := table.modify owner fun r => {r with continuing := r.continuing.join footprint}
          break
        owner := parents[owner]!
  for h : i in [:parents.size] do
    let ancestor := parents[i]
    if ancestor < table.size then
      let child := table[i]!
      table := table.modify ancestor (·.join child)
  return table

/-- Hold the traversal apart from lookup. Otherwise arity expansion can
    reconstruct the entire table for every loop that uses it. -/
def RegionEffects.analyze (plan : EffectPlan) (p : CheckedProc) (info : Info p) :
    Thunk (Array RegionEffects) := Thunk.mk fun _ => collect plan p info

end Vive.Core.Loops
