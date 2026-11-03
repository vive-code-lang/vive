-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

open Vive.Core

private def straightLine (width : Nat) : Proc × Array Instr := Id.run do
  let result : Slot := {name := "result", ty := .word, live := true}
  let locals := (List.range width).map fun i => {result with name := toString i, live := false}
  let proc : Proc := {(default : Proc) with args := [result], locals, yes := ["result"]}
  let mut code := #[]
  for i in [:width] do
    let next := code.size + 1
    code := code.push (.step (.set (i + 1) (.lit i.toUInt64)) next next)
  for i in [:4 * width] do
    let slot := i % width + 1
    let next := code.size + 1
    code := code.push (.step (.bin .add slot (.reg slot) (.reg 0)) next next)
  return (proc, code.push (.ret true))

@[noinline] private def graphSize (frame : Proc × Array Instr) : Nat :=
  (SSA.build frame.1 frame.2).sites.size

def main (args : List String) : IO Unit := do
  let [widthText, roundsText] := args | throw (IO.userError "expected WIDTH ROUNDS")
  let some width := widthText.toNat? | throw (IO.userError widthText)
  let some rounds := roundsText.toNat? | throw (IO.userError roundsText)
  let frame ← IO.mkRef (straightLine width)
  let mut sites := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do sites := sites + graphSize (← frame.get)
  IO.println s!"{(← IO.monoNanosNow) - start} {sites / rounds}"
