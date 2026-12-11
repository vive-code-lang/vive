import Vive.Core.SSA.Build
import Vive.Core.Optimize.CountedAccess
import Vive.Core.Optimize.RepeatedStores
import Vive.Core.Optimize.StructuredLoop.Plan
import Vive.Core.StripLoop

open Vive.Core

-- Original order is header 5, reads 3 and 8, addition 1, advance 7, latch 4.
-- Both byte loads can refuse at 2 without publishing the next iteration.
private def row (comparison : Cmp) (bound : Arg) : CheckedProc :=
  let args := [({name := "left", ty := .bytes, live := true} : Slot),
    {name := "right", ty := .bytes, live := true}, {name := "limit", ty := .word, live := true}]
  let locals := ["index","a","b","sum"].map fun name => ({name, ty := .word, live := true} : Slot)
  let p : Proc := {(default : Proc) with args, locals}
  let code : Array Instr := #[
    .jump 5, .step (.bin .add 6 (.reg 4) (.reg 5)) 7 7, .ret false,
    .step (.byteLoad 4 0 (.reg 3) .u8) 8 2, .jump 5,
    .step (.cmp comparison (.reg 3) bound) 3 6, .ret true,
    .step (.bin .add 3 (.reg 3) (.lit 1)) 4 4, .step (.byteLoad 5 1 (.reg 3) .u8) 1 2]
  -- All declared slots start live and neither exit of a load vacates them.
  CheckedProc.ofCode p code #[] (Array.replicate code.size (2^p.slots.length - 1))

private def fitted : Bool := Id.run do
  let p := row .lt (.reg 2)
  let #[region] := (Loops.discover p).regions | return false
  let some spine := Loops.Spine.read? p region | return false
  let some selected := CountedAccess.Loop.ofSpine? spine (StoredWord.analyze p) region (Thunk.mk fun _ => spine.unitTrip?) | return false
  return selected.first == 3 && selected.latch == 4 && selected.body == [3,8,1,7,4] &&
    selected.fields.map (·.need) == [.cursor 0 3 1, .cursor 1 3 1]

private def stripped : Bool := Id.run do
  let p := row .le (.reg 2)
  let [selected] := StripLoop.select p [4,5,6] (Loops.discover p) | return false
  return selected.pcs == [3,8,1] && selected.advance == 7 && selected.latch == 4

private def structured : Bool := Id.run do
  let p := row .lt (.lit 32)
  let #[region] := (Loops.discover p).regions | return false
  let some spine := Loops.Spine.read? p region | return false
  return (StructuredLoop.increment? spine).isSome && spine.pcs == [3,8,1,7] && spine.first == 3 && spine.latch == 4

#guard fitted
#guard stripped
#guard structured

-- Refusal preserves the load destination. When both exits continue there,
-- the loaded value prevents treating the destination as a stable cursor.
#guard Id.run do
  let p := row .lt (.reg 2)
  let joined := CheckedProc.ofCode p.decl (p.code.set! 3 (.step (.byteLoad 4 0 (.reg 3) .u8) 2 2))
  return (Loops.Advance.read? p 4 3 2).any (·.delta == 0) &&
    (Loops.Advance.read? joined 4 3 2).isNone

-- A post-tested field fill can decrement first; the two independent updates
-- follow original PCs 5 and 2 before the comparison at 1.
private def countFirst : Bool :=
  let args := [(Ty.mutbytes,"dst"),(.word,"cursor"),(.word,"left"),(.word,"value")].map
    fun (ty,name) => ({name,ty,live := true} : Slot)
  let p := CheckedProc.ofCode {(default : Proc) with args} #[
    .jump 4, .step (.cmp .eq (.reg 2) (.lit 0)) 6 4,
    .step (.bin .add 1 (.lit 2) (.reg 1)) 1 1, .ret false,
    .step (.byteStore 0 (.reg 1) (.reg 3) .u16le) 5 3,
    .step (.bin .sub 2 (.reg 2) (.lit 1)) 2 2, .ret true]
  (RepeatedStores.find? p 4).isSome

#guard countFirst
