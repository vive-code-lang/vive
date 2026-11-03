-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts

namespace Vive.Core.Loops.Ordered

inductive Transfer where
  | copy (source : Span)
  | fill (value : Arg)
  deriving Inhabited

/-- Execute a complete prefix, restore loop-carried words, then run the last
    scalar lap to publish all temporaries and take the original exit. -/
structure Bulk where
  transfer : Transfer
  destination : Span
  advances : List (Nat × Int)
  deriving Inhabited

private inductive Origin where
  | entry (arg : Arg) | loaded (pc : Nat) | computed
  deriving BEq, Inhabited

private structure Lap where
  values : Array Origin
  written : Std.HashSet Nat := {}
  live : Std.HashSet Nat := {}
  read : Option (Nat × ByteLayout) := none
  store : Option (Nat × ByteLayout × Origin) := none

private def Lap.uses (lap : Lap) (args : List Arg) : Lap := Id.run do
  let mut live := lap.live
  for a in args do
    if let .reg i := a then unless lap.written.contains i do live := live.insert i
  return {lap with live}

private def Lap.value (lap : Lap) : Arg → Origin
  | .reg i => lap.values[i]!
  | a => .entry a

private def Lap.write (lap : Lap) (dst : Nat) (value : Origin) : Lap :=
  {lap with written := lap.written.insert dst, values := lap.values.set! dst value}

private def Lap.step (s : Lap) (pc : Nat) : Op → Option Lap
  | .set d a => some ((s.uses [a]).write d (s.value a))
  | .bin _ d a b => some ((s.uses [a,b]).write d .computed)
  | .byteLoad d _ i layout => do
    guard (s.read.isNone && s.store.isNone)
    return {(s.uses [i]).write d (.loaded pc) with read := some (pc,layout)}
  | .byteStore _ i a layout => do
    guard s.store.isNone
    return {s.uses [i,a] with store := some (pc,layout,s.value a)}
  | _ => none

def bulk? (p : CheckedProc) (r : Region) (f : Facts p) (trip : Trip) (spans : Array Span) :
    Option Bulk := do
  guard (!trip.postTest && trip.test == r.header && spans.size ≤ 2)
  let mut lap : Lap := {values := (Array.range p.decl.slots.length).map fun i => .entry (.reg i)}
  lap := lap.uses [.reg trip.counter,trip.limit]
  let mut pc := trip.body
  for _ in [:r.members.size] do
    if pc == r.header then break
    guard (r.contains pc)
    match p.code[pc]! with
    | .jump dst => pc := dst
    | .step op yes _ => lap ← lap.step pc op; pc := yes
    | _ => none
  guard (pc == r.header)
  guard (lap.live.toList.all (p.occupied[r.header]?.getD 0).testBit)
  let (store,layout,value) ← lap.store
  let destination ← spans.find? (·.pc == store)
  guard (destination.step.natAbs == layout.bytes)
  let transfer : Transfer ← match lap.read,value with
    | some (read,input),.loaded use => do
      let source ← spans.find? (·.pc == read)
      guard (read == use && input == layout && source.step == destination.step)
      pure (.copy source)
    | none,.entry a => do
      guard (layout == .u8 && lap.value a == .entry a)
      if let .reg home := a then
        guard ((p.occupied[r.header]?.getD 0).testBit home && (p.graph.valueAt? r.header home).isSome)
      pure (.fill a)
    | _,_ => none
  let mut advances := []
  for home in lap.live.toList.mergeSort do
    if lap.written.contains home && lap.values[home]! != .entry (.reg home) then
      let induction ← f.recurrences.find? (·.home == home)
      advances := (home,induction.step) :: advances
  return ⟨transfer,destination,advances⟩

end Vive.Core.Loops.Ordered
