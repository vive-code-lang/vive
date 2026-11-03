import Vive.Core.Optimize.Loops.Inputs

open Vive.Core Vive.Core.Loops

private def word (name : String) (live := true) : Slot := {name, ty := .word, live}

private def observed (left right : UInt64) (replace recur : Option UInt64 := none)
    (external := false) (dispatch := false) : Option UInt64 := do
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
  (inputs.atHeader p r).lookup 0

#guard observed 7 7 == some 7
#guard observed 7 8 == none
#guard observed 7 7 (replace := some 91) == some 91
#guard observed 7 7 (recur := some 0) == some 7
#guard observed 7 7 (recur := some 1) == none
#guard observed 7 7 (external := true) == none
#guard observed 7 7 (dispatch := true) == some 3
#guard observed 8 8 (dispatch := true) == some 11
#guard observed 7 8 (dispatch := true) == none
