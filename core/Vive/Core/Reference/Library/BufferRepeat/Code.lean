-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

/-! Recognize the checked worker emitted by a buffer.repeat
    instruction, independently of its generated or linked name. -/
namespace Vive.Core.Reference.Library.BufferRepeat

def code : List Instr := [
  .step (.init 0 (.reg 1)) 1 12,
  .step (.cmp .eq (.reg 1) (.lit 0)) 10 2,
  .step (.scalar 3 (.copy 2)) 3 3,
  .step (.put 0 3) 4 11,
  .step (.len 4 0) 5 5,
  .step (.cmp .lt (.reg 4) (.reg 1)) 6 10,
  .step (.bin .sub 5 (.reg 1) (.reg 4)) 7 7,
  .step (.select .lt 6 (.reg 5) (.reg 4) (.reg 5) (.reg 4)) 8 8,
  .step (.extendWithin 0 (.lit 0) (.reg 6)) 9 11,
  .jump 4,.ret true,.step (.drop 0) 12 12,.ret false]

abbrev Worker (q : CheckedProc) := Library.Body q code 4

def worker? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Worker q)) := body? q code 4

end Vive.Core.Reference.Library.BufferRepeat
