import Vive.Compiler.Load
import Vive.Core.Run
import Vive.Core.Native.Prepare
import Vive.Core.Native.Operands

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected resident fault source")
  let p ← Vive.Compiler.load source
  let native ← IO.ofExcept (Native.Lowering.prepare p "fault_case" "vv_" false)
  let shared := native.workerFrames.any fun f =>
    let e := native.emitter f
    e.proc.code.any fun
      | .step (.object (.closePrefix dst src _)) .. => e.place dst == e.place src ++ ".f0"
      | _ => false
  unless shared do throw (IO.userError "the private array transfer copied the whole prefix")
  let entry ← IO.ofExcept (prepareHostEntry p "fault_case")
  for kind in [0,1,2] do
    for (i, expected, abrupt) in [(0, some 1, false), (1, none, true), (8, some 0, false),
        (2, some (if kind == 1 then 0 else 1), false)] do
      let (r,_) ← IO.ofExcept (entry.runObserved [.word kind,.word i] 100000)
      unless r.ok == !abrupt && r.fault.isSome == abrupt && r.word == expected &&
          r.elementsHeld == 0 && r.ownersCreated == 4 && r.ownersReleased.size == 4 do
        throw (IO.userError s!"resident fault {i}: {repr r}")
      if kind == 2 && abrupt && r.ownersReleased != #[2,1,0,3] then
        throw (IO.userError s!"array fault order {repr r.ownersReleased}")
      IO.println s!"{i} {r.ok} {r.word} {r.ownersReleased.size}"
