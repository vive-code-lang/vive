import Vive.Core.Optimize.EffectSummary
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Loops.Motion

open Vive.Core Vive.Core.Loops

private def step (pc : Nat) (op : Op) : Instr := .step op (pc+1) (pc+1)
private def motion (occupied : Nat) : Motion.Plan := Id.run do
  let words := (List.range 8).map fun i => ({name := toString i, ty := .word, live := true} : Slot)
  let decl : Proc := {(default : Proc) with args := words, yes := words.map (·.name)}
  let code : Array Instr := #[
    .step (.cmp .lt (.reg 0) (.reg 1)) 1 7,
    step 1 (.bin .xor 4 (.reg 2) (.reg 3)), step 2 (.bin .mul 5 (.reg 4) (.reg 2)),
    step 3 (.bin .mul 6 (.reg 0) (.lit 17)), step 4 (.bin .add 7 (.reg 5) (.reg 6)),
    step 5 (.bin .add 0 (.reg 0) (.lit 1)), .jump 0, .ret true]
  let p := CheckedProc.ofCode decl code #[] (Array.replicate code.size occupied)
  let region := (discover p).regions[0]!
  let defs := Definitions.build p (.standalone p)
  return Motion.select defs region (defs.facts region)

-- The two invariant values form a DAG. The third scratch word advances
-- modularly even when multiplying the source index crosses the word boundary.
private def agrees (p : Motion.Plan) (i x y : UInt64) : Bool := Id.run do
  let input : Arg → UInt64 := fun
    | .lit n => n
    | .reg k => #[i,UInt64.ofNat 48,x,y][k]!
  let mut scratch := p.initialize input
  let mut index := i
  for _ in [:17] do
    for (pc,expected) in [(1,x ^^^ y),(2,(x ^^^ y)*x),(3,index*17)] do
      let some (n,_) := p.at? pc | return false
      if scratch[n]! != expected then return false
    scratch := scratch.mapIdx fun n word => word + p.items[n]!.delta
    index := index+1
  return true

#guard agrees (motion 255) (UInt64.ofNat (2^63-4)) 0xfffffffffffffffe 0x731
#guard (motion 3).items.toList.map (·.pc) == [3]
#guard (motion 0).items.isEmpty
