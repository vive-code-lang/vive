import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Elision
import Vive.Core.Optimize.Loops.EntrySpan
import Vive.Core.Optimize.Loops.Ordered

open Vive.Core Vive.Core.Loops

private def step (pc : Nat) (op : Op) : Instr := .step op (pc+1) (pc+1)

private def frame (owner : Bool) : Proc :=
  let args := (List.range 10).map fun i =>
    ({name := toString i,ty := if i == 0 then (if owner then .owner else .mutbytes) else .word,
      live := true} : Slot)
  {(default : Proc) with name := "window",args,yes := args.map (·.name)}

-- Starting at cell one still reaches the end of a 64-cell view.
#guard Id.run do
  let slots := frame false
  let code := #[
    step 0 (.set 6 (.lit 1)), .step (.cmp .lt (.reg 6) (.reg 2)) 2 7,
    step 2 (.bin .mul 7 (.reg 6) (.lit 2)), .step (.byteLoad 8 0 (.reg 7) .u16le) 4 8,
    step 4 (.bin .add 1 (.reg 1) (.reg 8)), step 5 (.bin .add 6 (.reg 6) (.lit 1)),
    .jump 1, .ret true, .ret false]
  let p := CheckedProc.ofCode slots code (occupied := Array.replicate code.size (2^slots.args.length-1))
  let r := (discover p).regions[0]!
  let defs := Definitions.build p (.standalone p)
  let f := defs.facts r
  let plan := Ordered.select {records := [],procs := [p]} p r f defs (.pure f) (fun _ => false)
    (.pure (SSA.WordFacts.contextOf p #[])) (.pure {}) none
  let some (.counted _ variants) := plan.offer | return false
  let some c := variants[0]? | return false
  let some w := c.fit.windows[0]? | return false
  return w.fixed + w.rate * 64 == 128

-- Each lap reads two adjacent fields, starting one byte into the view.
-- A gate short by one byte covers the first field but misses the last.
#guard Id.run do
  let code := #[
    step 0 (.set 6 (.lit 0)), step 1 (.set 7 (.lit 1)), .step (.cmp .lt (.reg 6) (.reg 2)) 3 9,
    .step (.byteLoad 8 0 (.reg 7) .u16le) 4 10, step 4 (.bin .add 9 (.reg 7) (.lit 2)),
    .step (.byteLoad 1 0 (.reg 9) .u16le) 6 10, step 6 (.bin .add 7 (.reg 7) (.lit 4)),
    step 7 (.bin .add 6 (.reg 6) (.lit 1)), .jump 2, .ret true, .ret false]
  let p := CheckedProc.ofCode (frame false) code
  let r := (discover p).regions[0]!
  let trip : Trip := ⟨2,6,1,0,.reg 2,.less,3,9,false,.exact⟩
  let spans : Array Span := #[⟨3,0,2,.reg 7,1,0,4⟩,⟨5,0,2,.reg 7,1,2,4⟩]
  let propose := fun fixed => ({trip,spans,fit := {windows := #[⟨0,fixed,4⟩]}} : Ordered.Counted).approve? p r
  let some full := propose 1 | return false
  let some short := propose 0 | return false
  return full.fit.windows.size == 1 && short.fit.windows.isEmpty && short.fit.separate == spans

-- A failed search at the cursor also leaves the wider read checked.
-- Its success edge then proves a narrower read at the same address.
#guard Id.run do
  let code := #[step 0 (.set 6 (.lit 0)), .step (.cmp .lt (.reg 6) (.reg 2)) 2 7,
    .step (.byteLoad 8 0 (.reg 6) .u16le) 3 8, .step (.byteLoad 8 0 (.reg 6) .u64le) 4 8,
    .step (.byteLoad 8 0 (.reg 6) .u32le) 5 8, step 5 (.bin .add 6 (.reg 6) (.lit 8)),
    .jump 1, .ret true, .ret false]
  let p := CheckedProc.ofCode (frame false) code
  let pcs := #[2,3,4]
  return [pcs,pcs.reverse].all fun order =>
    let sites := Optimizer.Elision.selectSites p .opaque {} {} order
    pcs.map sites.pcs.contains == #[false,false,true]

-- The two incoming checks agree on eight bytes. The first access
-- can carry that fact forward, but byte eight still needs its check.
#guard Id.run do
  let code := #[step 0 (.len 6 0), .step (.cmp .eq (.reg 1) (.lit 0)) 2 3,
    .step (.cmp .le (.lit 8) (.reg 6)) 4 12, .step (.cmp .le (.lit 16) (.reg 6)) 4 12,
    step 4 (.set 7 (.lit 0)), .step (.cmp .lt (.reg 7) (.reg 2)) 6 11,
    .step (.byteLoad 8 0 (.lit 0) .u8) 7 12, .step (.byteLoad 8 0 (.lit 7) .u8) 8 12,
    .step (.byteLoad 8 0 (.lit 8) .u8) 9 12, step 9 (.bin .add 7 (.reg 7) (.lit 1)),
    .jump 5, .ret true, .ret false]
  let p := CheckedProc.ofCode (frame false) code
  let pcs := #[6,7,8]
  let sites := Optimizer.Elision.selectSites p .opaque {} {} pcs
  return pcs.map sites.pcs.contains == #[true,true,false]

-- The two preheaders check different initial offsets. Each overwrites its
-- length word with the exact subtraction before initializing the loop phi.
private def windowLoop (scale : Nat) (ordered fitted shrink : Bool) : CheckedProc := Id.run do
  let arm (pc start : Nat) (order capacity : Bool) : Array Instr := #[
    if order then .step (.cmp .le (.reg start) (.reg 5)) (pc+1) 22 else .jump (pc+1),
    step (pc+1) (.bin .sub 5 (.reg 5) (.reg start)),
    step (pc+2) (.divmod 8 9 (.reg 5) (.lit scale.toUInt64)),
    if capacity then .step (.cmp .le (.reg 2) (.reg 8)) (pc+4) 22 else .jump (pc+4),
    step (pc+4) (.set 6 (.reg start)), step (pc+5) (.set 7 (.reg 2)),
    if shrink && pc == 9 then .step (.shrinkTo 0 (.lit 0)) 16 22 else .jump 16]
  let store : Op := if shrink then .store 0 (.reg 6) (.lit 1)
    else .byteStore 0 (.reg 6) (.lit 1) (if scale == 2 then .u16le else .u8)
  let code := #[step 0 (.len 5 0), .step (.cmp .eq (.reg 4) (.lit 0)) 2 9] ++
    arm 2 1 true true ++ arm 9 3 ordered fitted ++
    #[.step (.cmp .eq (.reg 7) (.lit 0)) 21 17, .step store 18 22,
      step 18 (.bin .add 6 (.reg 6) (.lit scale.toUInt64)),step 19 (.bin .sub 7 (.reg 7) (.lit 1)),
      .jump 16,.ret true,.ret false]
  return CheckedProc.ofCode (frame shrink) code

private def proved (p : CheckedProc) (others : List CheckedProc := []) : Array Nat :=
  let graph : Checked := {records := [],procs := p :: others}
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  let info := discover p
  let region := info.regions[0]!
  let f := (Definitions.build p effects info).facts region
  let claimed := EntrySpan.covered (EntrySpan.prepare p effects) #[(region, f)] fun _ => false
  let base := Optimizer.Elision.start p graph (InputPlan.analyze graph) false
  let sites := Optimizer.Elision.selectSites p base.frames {} (Optimizer.Elision.hintsOf #[f]) (f.accesses.map (·.pc))
  -- Ask the verifier about every proposal, including candidates the
  -- initial loop analysis rejected for a weaker second entry.
  if claimed.toArray.all sites.pcs.contains then
    (f.accesses.map (·.pc)).filter sites.pcs.contains
  else #[]

#guard proved (windowLoop 1 true true false) == #[17]
#guard proved (windowLoop 2 true true false) == #[17]
#guard (proved (windowLoop 2 false true false)).isEmpty
#guard (proved (windowLoop 1 true false false)).isEmpty
#guard (proved (windowLoop 1 true true true)).isEmpty

-- The tested index need not start at zero or visit every element. Its
-- successful comparison bounds a field at i*2 on each individual lap.
private def indexedField (wide : Bool) : CheckedProc :=
  CheckedProc.ofCode (frame false) #[
    step 0 (.len 5 0),step 1 (.divmod 8 9 (.reg 5) (.lit 2)),
    .step (.cmp .le (.reg 2) (.reg 8)) 3 10,step 3 (.set 6 (.reg 1)),
    .step (.cmp .lt (.reg 6) (.reg 2)) 5 9,step 5 (.bin .mul 7 (.reg 6) (.lit 2)),
    .step (.byteStore 0 (.reg 7) (.lit 1) (if wide then .u32le else .u16le)) 7 10,
    step 7 (.bin .add 6 (.reg 6) (.lit 3)),.jump 4,.ret true,.ret false]

#guard proved (indexedField false) == #[6]
#guard (proved (indexedField true)).isEmpty

-- A helper trims the buffer only when it stops processing. The original
-- length covers every store reached through the helper's success edge.
-- Letting the trimmed buffer rejoin the loop loses that guarantee.
private def trimOnRefusal (resume : Bool) : Array Nat :=
  let decl := {frame true with name := "trim", args := (frame true).args.take 2, yes := ["0","1"], no := ["0","1"]}
  let helper := CheckedProc.ofCode decl #[
    .step (.cmp .eq (.reg 1) (.lit 0)) 1 2, .ret true,
    .step (.shrinkTo 0 (.lit 0)) 3 3, .ret false]
  let caller := CheckedProc.ofCode (frame true) #[
    step 0 (.len 5 0), step 1 (.set 6 (.lit 0)),
    .step (.cmp .lt (.reg 6) (.reg 5)) 3 7,
    .step (.call "trim" [] [0,1] []) 4 (if resume then 4 else 8),
    .step (.store 0 (.reg 6) (.lit 1)) 5 8,
    step 5 (.bin .add 6 (.reg 6) (.lit 1)), .jump 2, .ret true, .ret false]
    (calls := SSA.signatures [decl])
  proved caller [helper]

#guard trimOnRefusal false == #[4]
#guard (trimOnRefusal true).isEmpty

-- Two loops use the same saved length, but the second sees a shorter owner.
private def separateEntries : Std.HashSet Nat :=
  let loop (first : Nat) := #[
    step first (.set 6 (.lit 0)),
    .step (.cmp .lt (.reg 6) (.reg 5)) (first+2) (first+5),
    .step (.store 0 (.reg 6) (.lit 1)) (first+3) 13,
    step (first+3) (.bin .add 6 (.reg 6) (.lit 1)), .jump (first+1)]
  let p := CheckedProc.ofCode (frame true)
    (#[step 0 (.len 5 0)] ++ loop 1 ++ #[.step (.shrinkTo 0 (.reg 1)) 7 13] ++ loop 7 ++ #[.ret true,.ret false])
  let graph : Checked := {records := [], procs := [p]}
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  let info := discover p
  let defs := Definitions.build p effects info
  EntrySpan.covered (EntrySpan.prepare p effects (GapPlan.planAccesses p)) (info.regions.map fun r => (r,defs.facts r)) (fun _ => false)

#guard separateEntries.contains 3 && !separateEntries.contains 9

-- A successful division proves a byte fits in each complete cell.
-- A wider field also needs enough stride. Changing that stride on
-- one incoming path invalidates the relationship with the count.
private def productWindow (width : Nat) (checked changed : Bool) := Id.run do
  let p := CheckedProc.ofCode (frame false) #[
    step 0 (.len 5 0), .step (.divmod 8 9 (.reg 5) (.reg 1)) 2 12,
    if checked then .step (.cmp .le (.lit 4) (.reg 1)) 3 12 else .jump 3,
    .step (.cmp .eq (.reg 2) (.lit 0)) 4 5,
    if changed then step 4 (.set 1 (.reg 3)) else .jump 5,
    step 5 (.set 6 (.lit 0)), .step (.cmp .lt (.reg 6) (.reg 8)) 7 11,
    step 7 (.bin .mul 7 (.reg 6) (.reg 1)),
    .step (.byteStore 0 (.reg 7) (.lit 1) .u32le) 9 12,
    step 9 (.bin .add 6 (.reg 6) (.lit 1)), .jump 6,.ret true,.ret false]
  let graph : Checked := {records := [], procs := [p]}
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  let some region := (discover p).atHeader? 6 | return false
  return EntrySpan.coversProduct (EntrySpan.prepare p effects) region 0 width (.reg 8) (.reg 1)

#guard productWindow 1 false false
#guard productWindow 4 true false
#guard !productWindow 4 false false
#guard !productWindow 1 true true
