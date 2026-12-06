-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.SlotRestore

namespace Vive.Core.ElementCheck
open SlotRestore (Holder stableIndex)

/-- Each of these instructions tests for a resident element before doing
    anything else. On an unchanged place and index its decision is stable. -/
def lookup? : Op → Option (Nat × Arg)
  | .borrowCell _ store idx | .shas store idx | .stake store idx _ => some (store,idx)
  | _ => none

structure Fact where
  table : Holder
  index : Arg
  answer : Bool
  deriving DecidableEq

def ask (facts : List Fact) (op : Op) : Option Bool := do
  let (store,idx) ← lookup? op
  let hit ← facts.find? fun f => f.table == Holder.mk store [] && f.index == idx
  return hit.answer

def insert (used : Std.HashSet Arg) (facts : List Fact) (op : Op) (ok : Bool) :=
  match lookup? op with
  | none => facts
  | some (store,idx) =>
    let f := Fact.mk ⟨store,[]⟩ idx ok
    if !used.contains idx || facts.contains f then facts
    else (f :: facts).take Analysis.factLimit

def carry (op : Op) (ok : Bool) (f : Fact) : Option Fact := do
  guard (stableIndex f.index op ok)
  return {f with table := ← f.table.after? op ok}

/-- A lookup establishes an outcome on its input. Pass that fact through
    the same write analysis as earlier observations. A successful take
    consumes the place, so it cannot carry its own positive answer forward. -/
def next (used : Std.HashSet Arg) (op : Op) (ok : Bool) (facts : List Fact) :=
  (insert used facts op ok).filterMap (carry op ok)

def edges (q : CheckedProc) (used : Std.HashSet Arg) (pc : Nat) (facts : List Fact) :=
  match q.code[pc]? with
  | some (.jump dst) => [(dst,facts)]
  | some (.step op y n) =>
    let pass := (y,next used op true facts)
    if SlotRestore.refuses op then [pass, (n,next used op false facts)] else [pass]
  | _ => []

def intersect (a b : List Fact) := a.filter b.contains

/-- A holder can move through records, but a surviving index never
    changes its spelling. One site alone has no fact on its first visit. -/
private def repeated (p : CheckedProc) : Std.HashSet Arg := Id.run do
  let mut seen : Std.HashSet Arg := {}
  let mut used := {}
  for ins in p.code do
    let .step op .. := ins | continue
    let some (_,idx) := lookup? op | continue
    if seen.contains idx then used := used.insert idx
    else seen := seen.insert idx
  return used

def solve (p : CheckedProc) (used : Std.HashSet Arg) :=
  Analysis.forward p.code.size [] intersect (edges p used)

def sites (p : CheckedProc) : Array (Option Bool) :=
  let used := repeated p
  if used.isEmpty then #[] else
    match solve p used with
    | none => #[]
    | some before => p.code.mapIdx fun pc ins => match ins with
      | .step op .. => before[pc]?.join.bind (ask · op)
      | _ => none

end Vive.Core.ElementCheck
