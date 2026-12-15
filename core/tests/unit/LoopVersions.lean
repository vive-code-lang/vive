import Vive.Core.SSA.Build
import Vive.Core.Optimize.Versions
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.Loops.Sites
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.EffectSummary

open Vive.Core

private def procedure (types : List Ty) (code : Array Instr) : CheckedProc :=
  let args := types.zipIdx.map fun (ty,i) => ({ name := toString i, ty, live := true } : Slot)
  let decl : Proc := { (default : Proc) with args, yes := args.map (·.name) }
  CheckedProc.ofCode decl code #[] (Array.replicate code.size (2^types.length - 1))

-- The first loop uses two owners and its body precedes its header. The
-- second reads and writes one owner. Both have distinct refusal edges.
private def separateLoops : Bool := Id.run do
  let p := procedure [.word,.word,.word,.owner,.owner,.word] #[
    .jump 3,
    .step (.load 2 3 (.reg 0)) 5 7,
    .step (.store 4 (.reg 0) (.reg 2)) 6 8,
    .step (.cmp .lt (.reg 0) (.reg 1)) 1 9,
    .jump 3,
    .jump 2,
    .step (.bin .add 0 (.reg 0) (.lit 1)) 4 4,
    .ret false, .ret false,
    .step (.cmp .lt (.reg 5) (.reg 1)) 10 14,
    .step (.load 2 3 (.reg 5)) 11 7,
    .step (.store 3 (.reg 5) (.reg 2)) 12 8,
    .step (.bin .add 5 (.reg 5) (.lit 1)) 13 13,
    .jump 9, .ret true]
  let info := Loops.discover p
  let defs := Loops.Definitions.build p (.standalone p) info
  let choices := Optimizer.loopVersions info (info.regions.map (defs.facts ·)) defs.slotTable (fun _ => false)
  let some first := choices.find? (·.header == 3) | return false
  let some second := choices.find? (·.header == 9) | return false
  return first.unchecked 1 && first.unchecked 2 && !first.unchecked 10 &&
    second.unchecked 10 && second.unchecked 11 && !second.unchecked 2

#guard separateLoops

-- A second, disconnected counter leg with the same limit and exit reaches
-- a different operation. Only the actual closed cycle can jump to the limit.
private def closedCounter : Bool := Id.run do
  let test := Op.cmp .lt (.reg 0) (.reg 1)
  let bump := Op.bin .add 0 (.lit 1) (.reg 0)
  let p := procedure [.word,.word,.word] #[
    .step (.cmp .eq (.reg 2) (.lit 0)) 1 4, .step test 2 7,
    .step bump 3 3, .jump 1, .step test 5 7, .step bump 6 6,
    .jump 8, .ret true, .ret false]
  let cycles := CounterCycles.analyze p (Loops.discover p).cyclicPCs
  return (cycles.at? 1).isSome && (cycles.at? 4).isNone

#guard closedCounter
