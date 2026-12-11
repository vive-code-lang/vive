-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.LaneSchedule
import Vive.Core.Native.Operands

namespace Vive.Core.Native
open Loops.Lanes

namespace LoopLanes

def boundPlace (e : Emitter) (plan : Plan e.proc) (i : Nat) : String :=
  if plan.selects i then s!"lane_view{i}" else e.place i

def bindChoices (e : Emitter) (plan : Plan e.proc) : Array String := Id.run do
  let mut lines := #[]
  let place := boundPlace e plan
  for choice in plan.streams.choices do
    let test := condition e.arg choice.test
    let (primary,other) := (e.place choice.view, e.place choice.alternative)
    let (left,right) := if choice.primaryOnTrue then (primary,other) else (other,primary)
    let selected := fun field => s!"{test} ? {left}.{field} : {right}.{field}"
    lines := lines.push ("  const vv_bytes " ++ place choice.view ++ " = {" ++
      selected "data" ++ ", " ++ selected "len" ++ "};")
  return lines

end LoopLanes

private def imageEntry? (e : Emitter) (source : ImageSource) (count : Nat) (index : String) : Option String :=
  match source with
  | .worker worker => do
    let image ← e.rowImage? worker
    guard (image.count == count)
    return s!"{image.symbol worker}[{index}]"
  | .cells slot => do
    let elem ← e.slots[slot]!.ty.sliceElement?
    return e.layout.typedCell elem (e.storagePlace slot) index true

/-- Resolve the selected worker's names, live results and table reads once
    before choosing how to run a group. -/
def Emitter.laneFrame (e : Emitter) (plan : Plan e.proc) : LaneFrame e.proc where
  plan
  writes := plan.writebacks.filter fun (slot, _) => !e.discardedDivResults.contains slot
  arg := e.arg
  place := LoopLanes.boundPlace e plan
  namePrefix := e.layout.namePrefix
  imageEntry? := imageEntry? e
  slots := e.slots
  storedWords := e.storedWords
  admittedByteLoans := e.admittedByteLoans

end Vive.Core.Native
