-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeSet.Basic
import Vive.Core.IR.ControlFlow
import Vive.Core.Check.LoanLiveness.Uses

/-! Trace a rejected loan back to the source sites that could have bound it. -/
namespace Vive.Core.Check.LoanLiveness

/-- For a rejected slot, each successor records whether the edge
    binds the holder, vacates it or preserves its incoming binding. -/
def bindingEffects (p : Program) (d : Proc) (code : Array Instr) (holder : Nat) :
    Array (List (Nat × Option Bool)) :=
  let slots := d.slots.toArray
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  code.map fun ins =>
    let u := uses callees d slots ins
    ins.edges none fun _ ok =>
      let e := if ok then u.yes else u.no
      if e.live.contains holder then (if u.read.contains holder then none else some true)
      else if e.written.contains holder then some false else none

def locateBindings (d : Proc) (code : Array Instr) (pc holder : Nat) (edges : Array (List (Nat × Option Bool))) :
    List String := Id.run do
  let slots := d.slots.toArray
  let reaches := backwardBits code fun i live =>
    if i == pc || edges[i]!.any (fun (dst,change) => change.isNone && live[dst]! != 0) then 1 else 0
  let slot := slots[holder]!
  let mut sites : Std.TreeSet String := {}
  if reaches[0]! != 0 && slot.live then sites := sites.insert (slot.location.getD d.location)
  for h : i in [:edges.size] do
    if edges[i].any (fun (dst,change) => change == some true && reaches[dst]! != 0) then
      sites := sites.insert d.body[i]!.location
  return sites.toList

/-- Reconstruct the reaching bindings for a rejected access using the same
    per-exit effects as the lifetime solve. Carry one demand backwards until
    the slot is bound or vacated. Successful admission keeps no history. -/
def bindingSites (p : Program) (d : Proc) (code : Array Instr) (pc holder : Nat) : List String :=
  locateBindings d code pc holder (bindingEffects p d code holder)

end Vive.Core.Check.LoanLiveness
