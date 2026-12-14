-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

/-! Recognize the checked worker emitted by a buffer.repeat
    instruction, independently of its generated or linked name. -/
namespace Vive.Core.Reference.Library.BufferRepeat

/-- Instantiating a generic copy at word lowers it to a word assignment. -/
def seedOp (wordCopy : Bool) (dst := 3) : Op :=
  if wordCopy then .set dst (.reg 2) else .scalar dst (.copy 2)

def code (wordCopy : Bool) : List Instr := [
  .step (.init 0 (.reg 1)) 1 12,
  .step (.cmp .eq (.reg 1) (.lit 0)) 10 2,
  .step (seedOp wordCopy) 3 3,
  .step (.put 0 3) 4 13,
  .step (.len 4 0) 5 5,
  .step (.cmp .lt (.reg 4) (.reg 1)) 6 10,
  .step (.bin .sub 5 (.reg 1) (.reg 4)) 7 7,
  .step (.select .lt 6 (.reg 5) (.reg 4) (.reg 5) (.reg 4)) 8 8,
  .step (.extendWithin 0 (.lit 0) (.reg 6)) 9 11,
  .jump 4,.ret true,.step (.drop 0) 12 12,.ret false,.step (.drop 3) 11 11]

abbrev Worker (q : CheckedProc) (wordCopy : Bool) := Library.Body q (code wordCopy) 4

abbrev Selected (q : CheckedProc) := {wordCopy : Bool // Worker q wordCopy}

def worker? [DecidableEq Instr] (q : CheckedProc) : Option (Selected q) := do
  let wordCopy := (q.code[2]? : Option Instr) matches some (.step (.set ..) ..)
  let ⟨body⟩ ← body? q (code wordCopy) 4
  return ⟨wordCopy,body⟩

end Vive.Core.Reference.Library.BufferRepeat
