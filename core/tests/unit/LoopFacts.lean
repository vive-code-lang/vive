import Vive.Core.Optimize.EffectSummary
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.SSA.WordFacts

open Vive.Core Vive.Core.Loops

private def facts (p : CheckedProc) (r : Region) : Facts p := (Definitions.build p (.standalone p)).facts r

private def word (s : String) := ({name := s, ty := .word, live := true} : Slot)
private def step (pc : Nat) (op : Op) : Instr := .step op (pc+1) (pc+1)

private def check (code : Array Instr) : CheckedProc :=
  let args := [word "i", word "stop", word "side", word "tmp",
    ({name := "view", ty := .bytes, live := true} : Slot), word "out"]
  CheckedProc.ofCode {(default : Proc) with args, yes := args.map (·.name)} code

-- The input reaching the join through a copy is small only on the taken edge.
private def joinedGuard (high : Arg) := check #[
  .step (.cmp .lt (.reg 0) (.lit 4)) 3 1,
  step 1 (.set 3 high), .jump 4, step 3 (.set 3 (.reg 0)),
  .step (.cmp .lt (.reg 3) (.lit 4)) 5 6, .ret true, .ret false]

#guard Id.run do
  let decide : Arg → Std.HashMap Nat Bool := fun high =>
    let c := SSA.WordFacts.contextOf (joinedGuard high) #[]
    (SSA.WordFacts.decisions c).run' {}
  return (decide (.lit 3))[4]? == some true && ((decide (.reg 0))[4]?).isNone

-- A selected endpoint inherits its edge's bound only when it is a comparand.
#guard Id.run do
  let endpoint := fun (below : Arg) =>
    let p := check #[step 0 (.select .le 3 (.lit 16) (.reg 0) (.lit 0) below),
      .step (.cmp .lt (.reg 3) (.lit 16)) 2 3, .ret true, .ret false]
    let facts : Std.HashMap Nat Bool := (SSA.WordFacts.decisions (SSA.WordFacts.contextOf p #[])).run' {}
    facts[1]?
  return endpoint (.reg 0) == some true && (endpoint (.reg 1)).isNone

-- Two latches advance by equal expressions through different temporary homes.
-- A two-byte access uses a scaled, shifted index on one arm.
private def joined (other : UInt64) : CheckedProc := check #[
  .step (.cmp .lt (.reg 0) (.reg 1)) 1 11, .step (.cmp .eq (.reg 2) (.lit 0)) 2 8,
  step 2 (.bin .shl 3 (.reg 0) (.lit 1)), step 3 (.bin .add 3 (.reg 3) (.lit 1)),
  .step (.byteLoad 5 4 (.reg 3) .u16le) 5 12, step 5 (.set 3 (.reg 0)),
  step 6 (.bin .add 0 (.reg 3) (.lit 1)), .jump 0,
  step 8 (.bin .add 3 (.reg 0) (.lit other)), step 9 (.bin .sub 0 (.reg 3) (.lit 1)),
  .jump 0, .ret true, .ret false]

private def joinedOK : Bool := Id.run do
  let p := joined 2
  let f := facts p (discover p).regions[0]!
  let some t := f.trip | return false
  let some s := f.accesses.find? (·.pc == 4) | return false
  return t.kind == .upper && t.step == 1 && t.count? 2 5 == some 3 &&
    t.count? 5 2 == some 0 && s.base == .reg 0 && s.scale == 2 && s.offset == 1 &&
    s.step == 2 && s.fits 2 3 11 && !s.fits 2 3 10

#guard joinedOK
#guard let p := joined 3; (facts p (discover p).regions[0]!).trip.isNone

-- A constant entry condition makes the conflicting second latch unreachable.
#guard Id.run do
  let p := joined 3
  let r := (discover p).regions[0]!
  let guards := entryGuards p r
  let f := (Definitions.build p (.standalone p)).facts r guards.toList
  return guards == #[(2,0)] && f.guards == guards.toList && f.trip.any (·.step == 1)

-- A comparison already resolved on the ordinary path needs no entry
-- guard. Taking its second edge removes the byte read from the loop.
#guard Id.run do
  let p := joined 2
  let info := discover p
  let decisions := (SSA.WordFacts.decisions (SSA.WordFacts.contextOf p #[none,none,some 1])).run' {}
  let defs := (Definitions.build p (.standalone p) info).resolve info decisions
  let f := defs.facts info.regions[0]!
  return f.guards.isEmpty && f.trip.any (·.step == 1) && f.accesses.isEmpty

-- The comparison sees the already decremented counter. One lap is mandatory.
private def descending : CheckedProc := check #[
  .step (.byteLoad 5 4 (.reg 0) .u16le) 1 4, step 1 (.bin .sub 0 (.reg 0) (.lit 2)),
  .step (.cmp .lt (.reg 1) (.reg 0)) 0 3, .ret true, .ret false]

#guard Id.run do
  let f := facts descending (discover descending).regions[0]!
  let some t := f.trip | return false
  let some s := f.accesses[0]? | return false
  return t.postTest && t.phase == -2 && t.step == -2 && t.count? 8 2 == some 3 &&
    t.count? 2 8 == some 1 && (t.count? 1 8).isNone && s.fits 8 3 10 && !s.fits 8 3 9

-- A two-entry cycle can stay inside one lap without creating a child loop.
-- Removing its refusal edge back to instruction 2 makes the trip exact.
#guard Id.run do
  let exact := fun (refusal : Nat) =>
    let p := check #[
      .step (.cmp .lt (.reg 0) (.reg 1)) 1 6,
      .step (.cmp .eq (.reg 2) (.lit 0)) 2 3,
      .step (.cmp .eq (.reg 2) (.lit 1)) 3 4,
      .step (.cmp .eq (.reg 2) (.lit 2)) 4 refusal,
      step 4 (.bin .add 0 (.reg 0) (.lit 1)), .jump 0, .ret true]
    exactLaps p (discover p).regions[0]! 0
  return !exact 2 && exact 4

-- At the end of the unsigned word domain, a stride which skips the stop
-- may wrap into another full pass. Equality termination also needs divisibility.
private def limitTrip (relation : IR.WordRelation) (stride : Int) : Trip :=
  ⟨0,0,stride,0,.reg 1,relation,1,2,false,.exact⟩

#guard ((limitTrip .less 2).count? (UInt64.size-2) (UInt64.size-1)).isNone
#guard (limitTrip .different (-3)).count? 17 5 == some 4
#guard ((limitTrip .different (-3)).count? 17 6).isNone
#guard (limitTrip .atMost 3).count? 2 8 == some 3
#guard (limitTrip .greater (-2)).count? 0 1 == some 0

-- A stream may begin on either external edge. Reusing just one incoming
-- expression would incorrectly remove the bounds check on the other path.
private def entryScale (other : UInt64) : Option UInt64 := do
  let p := check #[
    .step (.cmp .eq (.reg 2) (.lit 0)) 1 3,
    step 1 (.bin .mul 3 (.reg 1) (.lit 2)), .jump 5,
    step 3 (.bin .mul 3 (.lit other) (.reg 1)), .jump 5,
    .step (.cmp .lt (.reg 0) (.reg 1)) 6 10,
    .step (.byteLoad 5 4 (.reg 3) .u16le) 7 11,
    step 7 (.bin .add 3 (.reg 3) (.lit 2)), step 8 (.bin .add 0 (.reg 0) (.lit 1)),
    .jump 5, .ret true, .ret false]
  let r ← (discover p).regions[0]?
  let defs := Definitions.build p (.standalone p)
  let f := defs.facts r
  let t ← f.trip
  let expr ← ((defs.entryBases r t.limit f.accesses)[0]?).join
  guard (expr.atom == p.graph.valueAt? r.header 1 && expr.offset == 0)
  return expr.scale

#guard entryScale 2 == some 2
#guard (entryScale 3).isNone
