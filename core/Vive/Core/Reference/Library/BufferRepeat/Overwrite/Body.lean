-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Model

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Collection.Dense.Batch

def code (prepare : ProcInstance) : List Instr := [
  .step (.bin .add 5 (.reg 1) (.reg 2)) 1 1,
  .step (.cmp .le (.reg 1) (.reg 5)) 2 8,
  .step (.set 4 (.reg 5)) 3 3,
  .step (.len 6 0) 4 4,
  .step (.cmp .lt (.reg 6) (.reg 5)) 5 6,
  .step (callOp prepare [0, 1, 4]) 6 8,
  .step (.fillRange 0 (some (.reg 1)) (.reg 4) 3) 7 8,
  .ret true,.ret false]

structure Writes (p : Checked) (q : CheckedProc) where
  prepare : Library.Worker p (Prepare.Prepares p)
  body : Body q (code prepare.target) 3

def Writes.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Writes p q) := do
  let prepare ← Library.Worker.find? p q 5 (Prepare.read? p)
  let proof ← body? q (code prepare.target) 3
  return ⟨prepare,proof.down⟩

namespace Request
variable (r : Request)

def slots (xs : Array Value) (length : Option Value := word r.live.size.toUInt64)
    (past sum : Option Value := word r.stop.toUInt64) : Slots :=
  #[some (.buffer r.cap xs),word r.first,word r.count,some r.value,past,sum,length]

theorem publicSlots : Prefix (r.args xs) (r.slots xs length past sum) := rfl

end Request
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
