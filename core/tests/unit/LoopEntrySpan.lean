import Vive.Core.Optimize.Loops.EntrySpan

open Vive.Core Vive.Core.Loops

private def step (pc : Nat) (op : Op) : Instr := .step op (pc+1) (pc+1)

private def frame (owner : Bool) : Proc :=
  let args := (List.range 10).map fun i =>
    ({name := toString i,ty := if i == 0 then (if owner then .owner else .mutbytes) else .word,
      live := true} : Slot)
  {(default : Proc) with name := "window",args,yes := args.map (·.name)}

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

private def proved (p : CheckedProc) : Array Nat :=
  let graph : Checked := {records := [],procs := [p]}
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  let region := (discover p).regions[0]!
  EntrySpan.covered (Thunk.mk fun _ => EntrySpan.prepare p effects) region (facts p region) fun _ => false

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
