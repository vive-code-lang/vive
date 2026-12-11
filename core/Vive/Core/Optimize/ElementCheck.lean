-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Solver
import Vive.Core.Optimize.SlotRestore.Holder

namespace Vive.Core.ElementCheck
open SlotRestore (Holder)

/-- Each of these instructions tests for a resident element before doing
    anything else. On an unchanged place and index its decision is stable. -/
def lookup? : Op → Option (Nat × Arg)
  | .borrowCell _ store idx | .shas store idx | .stake store idx _ => some (store,idx)
  | _ => none

/-- On the selected edge the first word is strictly below the second. -/
def less? : Op → Option (Arg × Arg × Bool)
  | .cmp .lt i n => some (i,n,true)
  | .cmp .le n i => some (i,n,false)
  | .cmp .eq (.lit 0) n | .cmp .eq n (.lit 0) => some (.lit 0,n,false)
  | _ => none

inductive Claim where
  | tested (ok : Bool)
  | length
  | within
  deriving DecidableEq

/-- Only dense accesses turn an extent bound into membership. -/
def Claim.decision (dense : Bool) : Claim → Option Bool
  | .tested ok => some ok
  | .within => if dense then some true else none
  | .length => none

structure Fact where
  table : Holder
  index : Arg
  claim : Claim
  deriving DecidableEq

/-- Membership in these stores follows from the element count alone. -/
def denseStore : Ty → Bool
  | .cell _ | .ref (.cell _) | .array .. | .ref (.array ..) | .buf _ | .ref (.buf _) | .slice _ => true
  | _ => false

def ask (dense : Nat → Bool) (facts : List Fact) (op : Op) : Option Claim := do
  let (store,idx) ← lookup? op
  let hit ← facts.find? fun f => f.table == Holder.mk store [] && f.index == idx &&
    (f.claim.decision (dense store)).isSome
  return hit.claim

private abbrev Indices := Std.HashSet Arg

structure Demand where
  repeated : Indices
  measured : Indices := {}
  compared : Indices := {}
  dense : Nat → Bool := fun _ => false

/-- Look for another lookup at the same index or a comparison of the
    index against a register written by len. Holder names can change. -/
def demand (p : CheckedProc) : Demand := Id.run do
  let slots := p.decl.indexedSlots
  let dense := fun i => denseStore slots.get[i]!.ty
  let mut seen : Indices := {}
  let mut lengths : Indices := {}
  let mut borrows : Indices := {}
  let mut used := {}
  for ins in p.code do
    let .step op .. := ins | continue
    if let .len dst store := op then
      if dense store then lengths := lengths.insert (.reg dst)
    let some (table,idx) := lookup? op | continue
    if dense table then borrows := borrows.insert idx
    if seen.contains idx then used := used.insert idx
    else seen := seen.insert idx
  if borrows.isEmpty || lengths.isEmpty then return {repeated := used}
  let mut measured := {}
  let mut compared := {}
  for ins in p.code do
    let .step op .. := ins | continue
    let some (idx,len,_) := less? op | continue
    if borrows.contains idx && lengths.contains len then
      measured := measured.insert len
      compared := compared.insert idx
  return ⟨used,measured,compared,dense⟩

def observe? (used : Demand) (op : Op) (ok : Bool) : Option Fact := do
  let (store,idx) ← lookup? op
  guard (used.repeated.contains idx)
  return ⟨⟨store,[]⟩,idx,.tested ok⟩

def derive? (used : Demand) (op : Op) (ok : Bool) (facts : List Fact) : Option Fact := do
  if let .len dst table := op then
    guard (ok && dst != table && used.measured.contains (.reg dst) && used.dense table)
    return ⟨⟨table,[]⟩,.reg dst,.length⟩
  let (idx,limit,edge) ← less? op
  guard (edge == ok && used.compared.contains idx)
  let length ← facts.find? fun f => f.claim == .length && f.index == limit
  return ⟨length.table,idx,.within⟩

def remember (facts : List Fact) : Option Fact → List Fact
  | none => facts
  | some f =>
    if facts.contains f then facts
    else (f :: facts).take Analysis.factLimit

def carry (op : Op) (ok : Bool) (f : Fact) : Option Fact := do
  return {f with table := ← f.table.indexedAfter? f.index op ok}

def survives (writes : List Nat) (f : Fact) :=
  !writes.contains f.table.slot && f.index.onRegister (fun i => !writes.contains i)

/-- Share the write summary across the keys and places of all facts. -/
def carryAll (op : Op) (ok : Bool) (facts : List Fact) :=
  if facts.isEmpty then [] else
    match SlotRestore.overwrites? op ok with
    | some [] => facts
    | some writes => facts.filter (survives writes)
    | none => facts.filterMap (carry op ok)

/-- A lookup tests the input place. A length is measured into a fresh
    register. Follow both by the same write and relocation analysis. -/
def next (used : Demand) (op : Op) (ok : Bool) (facts : List Fact) :=
  let ready := remember facts (observe? used op ok)
  let saved := carryAll op ok ready
  remember saved (derive? used op ok saved)

def edges (q : CheckedProc) (used : Demand) (pc : Nat) (facts : List Fact) :=
  CallFrame.outcomes q.code[pc]? facts fun op ok => next used op ok facts

def intersect (a b : List Fact) := a.filter b.contains

def solve (p : CheckedProc) (used : Demand) :=
  Analysis.forward p.code.size [] intersect (edges p used)

def sites (p : CheckedProc) : Array (Option Claim) :=
  let used := demand p
  if used.repeated.isEmpty && used.measured.isEmpty then #[] else
    match solve p used with
    | none => #[]
    | some before => p.code.mapIdx fun pc ins => match ins with
      | .step op .. => before[pc]?.join.bind (ask used.dense · op)
      | _ => none

end Vive.Core.ElementCheck
