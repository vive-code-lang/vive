-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Initialization.Prefix

open Vive.Core

-- Produce a prefix of at most eight values. The producer can finish at
-- its requested limit or after a refused store. Both exits use the same
-- guarded reader, including the zero-trip case.
private def batch : Array Instr := #[
  .step (.set 2 (.lit 17)) 1 1,
  .step (.object (.fill 3 2 8)) 2 2,
  .step (.set 4 (.lit 0)) 3 3,
  .step (.cmp .lt (.reg 4) (.reg 0)) 4 8,
  .step (.set 5 (.reg 4)) 5 5,
  .step (.exchange 3 (.reg 4) 5) 6 8,
  .step (.clear 5) 7 7,
  .step (.bin .add 4 (.reg 4) (.lit 1)) 3 3,
  .step (.cmp .lt (.reg 1) (.reg 4)) 9 11,
  .step (.borrowCell 6 3 (.reg 1)) 10 11,
  .step (.drop 6) 11 11,
  .ret true]

private def selected (code : Array Instr) : Std.HashSet Nat :=
  let args := ["limit","index"].map fun name => ({name,ty := .word,live := true} : Slot)
  let locals := [("initial",.word),("cells",.array 8 .word),("count",.word),
    ("value",.word),("item",.ref .word)].map fun (name,ty) => ({name,ty} : Slot)
  let decl := { (default : Proc) with name := "batch", args, locals }
  Initialization.Prefix.sites (CheckedProc.ofCode decl code) []

#guard (selected batch).contains 1 && (selected batch).contains 5

-- A hole at zero, an advance after refusal, entry past the read guard,
-- a retained old value, and a second fill with the old cursor each
-- leave an observable dependency on the repeated initializer.
#guard (selected (batch.set! 2 (.step (.set 4 (.lit 1)) 3 3))).isEmpty
#guard (selected (batch.set! 5 (.step (.exchange 3 (.reg 4) 5) 6 7))).isEmpty
#guard (selected (batch.set! 3 (.step (.cmp .lt (.reg 4) (.reg 0)) 4 9))).isEmpty
#guard (selected (batch.set! 6 (.step (.set 2 (.reg 5)) 7 7))).isEmpty
#guard (selected ((batch.set! 7 (.step (.bin .add 4 (.reg 4) (.lit 1)) 12 12)).push
  (.step (.object (.fill 3 2 8)) 3 3))).isEmpty

-- Both readers must be justified. The second can run even if the
-- first guard fails, and its bound may name a different slot.
private def twice (count : Nat) : Array Instr :=
  let code := batch.set! 8 (.step (.cmp .lt (.reg 1) (.reg 4)) 9 12)
  let code := code.set! 10 (.step (.drop 6) 12 12)
  let code := code.push (.step (.cmp .lt (.reg 1) (.reg count)) 13 11)
  let code := code.push (.step (.borrowCell 6 3 (.reg 1)) 14 11)
  code.push (.step (.drop 6) 11 11)

#guard (selected (twice 4)).contains 1
#guard (selected (twice 2)).isEmpty
