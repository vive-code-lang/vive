import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.Optimize.Loops.Lanes.Helpers

open Vive.Core Vive.Core.Loops

private def word (name : String) (live := true) : Slot := {name, ty := .word, live}

private def observed (left right : UInt64) (replace recur : Option UInt64 := none)
    (external := false) (dispatch := false) (localOnly := false) : Option UInt64 := do
  let root : Proc := {(default : Proc) with
    name := "root", args := [word "control"], locals := [word "actual" false]
    yes := ["control"], no := ["control"]}
  let worker : Proc := {(default : Proc) with
    name := "worker", args := [word "value"], locals := [word "next" false]
    yes := ["value"], no := ["value"]}
  let calls := SSA.signatures [root,worker]
  let call := fun target arg yes no => (IR.Instruction.step (.call target [] [arg] []) yes no : Instr)
  let entry := CheckedProc.ofCode root #[
    .step (.cmp .eq (.reg 0) (.lit 0)) 1 3,
    .step (.set 1 (.lit left)) 2 2, call "worker" 1 5 6,
    .step (.set 1 (.lit right)) 4 4, call "worker" 1 5 6, .ret true, .ret false] (calls := calls)
  let first : Instr := replace.elim (.jump 1) fun n => .step (.set 0 (.lit n)) 1 1
  let body := if dispatch then #[
      .step (.cmp .eq (.reg 0) (.lit 7)) 1 2,
      .step (.set 0 (.lit 3)) 3 3, .step (.set 0 (.lit 11)) 3 3,
      .step (.cmp .lt (.reg 0) (.lit 100)) 4 5, .jump 3, .ret true]
    else match recur with
    | none => #[first, .step (.cmp .lt (.reg 0) (.lit 100)) 2 3, .jump 1, .ret true]
    | some delta => #[first, .step (.cmp .lt (.reg 0) (.lit 100)) 2 5,
        .step (.bin .add 1 (.reg 0) (.lit delta)) 3 3, call "worker" 1 4 5, .jump 1, .ret true]
  let p := CheckedProc.ofCode worker body (calls := calls)
  let callback := ({(default : ResidentCall) with target := "worker"} : ResidentCall)
  let graph : Checked := {
    records := [], procs := [entry,p]
    residentEdits := if external then [("resident",callback)] else []}
  let inputs := Inputs.build graph root.name (some {})
  let r ← (discover p).regions[0]?
  (inputs.atHeader p r localOnly).lookup 0

#guard observed 7 7 == some 7
#guard observed 7 8 == none
#guard observed 7 7 (replace := some 91) == some 91
#guard observed 7 7 (recur := some 0) == some 7
#guard observed 7 7 (recur := some 1) == none
#guard observed 7 7 (external := true) == none
#guard observed 7 7 (dispatch := true) == some 3
#guard observed 8 8 (dispatch := true) == some 11
#guard observed 7 8 (dispatch := true) == none

-- Call sites disagree on the input. A local assignment can still make
-- the value constant in a loop that calls the worker.
#guard observed 7 8 (recur := some 1) (localOnly := true) == none
#guard observed 7 8 (replace := some 91) (recur := some 1) (localOnly := true) == some 91

/-- An unknown host input need not hide a closed call elsewhere in the root.
    Both successful result homes feed the same header value. -/
private def quotientAndRemainder (divisor : Option UInt64) : Option UInt64 := do
  let root : Proc := {(default : Proc) with
    name := "root", args := [word "host"]
    locals := ["n","d","q","r","sum"].map (word · false), yes := ["host"], no := ["host"]}
  let division : Proc := {(default : Proc) with
    name := "divide"
    args := [word "n",word "d",word "q" false,word "r" false],
    yes := ["n","d","q","r"], no := ["n","d"]}
  let calls := SSA.signatures [root,division]
  let helper := CheckedProc.ofCode division #[
    .step (.divmod 2 3 (.reg 0) (.reg 1)) 1 2, .ret true, .ret false] (calls := calls)
  let entry := CheckedProc.ofCode root #[
    .step (.set 1 (.lit 11)) 1 1, .step (.set 2 (divisor.elim (.reg 0) (fun n => .lit n))) 2 2,
    .step (.call "divide" [] [1,2,3,4] []) 3 7, .step (.bin .add 5 (.reg 3) (.reg 4)) 4 4,
    .step (.cmp .lt (.reg 0) (.reg 5)) 5 6, .jump 4, .ret true, .ret false] (calls := calls)
  let graph : Checked := {records := [], procs := [entry,helper]}
  let retained := InputPlan.analyze graph
  let effects := EffectPlan.build graph retained
  let inputs := Inputs.build graph root.name (some retained) (Lanes.Helpers.wordOutputs? effects)
  let loop ← (discover entry).regions[0]?
  (inputs.atHeader entry loop).lookup 5

#guard quotientAndRemainder (some 4) == some 5
#guard quotientAndRemainder (some 0) == none
#guard quotientAndRemainder none == none

-- The index loaded from a local cell selects a byte in the incoming
-- view. Both operations retain the view descriptor for the caller.
#guard (ByteInputs.collect 0 [
  .step (.borrowCell 2 1 (.lit 0)) 1 5,
  .step (.scalar 3 (.project 2 ⟨true,[]⟩)) 2 5,
  .step (.drop 2) 3 5,
  .step (.byteLoad 4 0 (.reg 3) .u8) 4 5,
  .ret true, .ret false] []).isSome
