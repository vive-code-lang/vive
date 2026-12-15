-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Model

/-! Check the actual cut and extension workers. The specialization
    supplies the storage width as a literal. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Collection.Dense.Batch

def copySeed (w : Bool) : Op :=
  if w then .set 17 (.reg 3) else .scalar 17 (.copy 3)

def code (w : Bool) (stride : UInt64) (prepare extend : ProcInstance) : List Instr := [
  .step (.bin .add 5 (.reg 1) (.reg 2)) 1 1,
  .step (.cmp .le (.reg 1) (.reg 5)) 2 45,
  .step (.set 4 (.reg 5)) 3 3,
  .step (.set 7 (.lit stride)) 4 4,
  .step (.select .lt 6 (.lit 1) (.reg 7) (.reg 7) (.lit 1)) 5 5,
  .step (.cmp .eq (.reg 6) (.lit 1)) 8 6,
  .step (.divmod 9 26 (.lit 2048) (.reg 6)) 7 45,
  .step (.cmp .le (.reg 2) (.reg 9)) 8 10,
  .step (.set 8 (.reg 5)) 9 9,
  .jump 13,
  .step (.divmod 10 26 (.lit 256) (.reg 6)) 11 45,
  .step (.select .lt 11 (.lit 1) (.reg 10) (.reg 10) (.lit 1)) 12 12,
  .step (.bin .add 8 (.reg 1) (.reg 11)) 13 13,
  .step (.len 12 0) 14 14,
  .step (.cmp .lt (.reg 12) (.reg 5)) 15 16,
  .step (callOp prepare [0, 1, 4]) 16 45,
  .step (.len 13 0) 17 17,
  .step (.cmp .lt (.reg 13) (.reg 8)) 18 20,
  .step (callOp extend [0, 8, 3]) 19 45,
  .jump 29,
  .step (.set 14 (.reg 8)) 21 21,
  .step (.set 16 (.reg 1)) 22 22,
  .step (.cmp .lt (.reg 16) (.reg 8)) 23 29,
  .step (.set 15 (.reg 16)) 24 24,
  .step (copySeed w) 25 25,
  .step (.exchange 0 (.reg 16) 17) 26 45,
  .step (.clear 17) 27 27,
  .step (.bin .add 16 (.reg 16) (.lit 1)) 28 28,
  .jump 22,
  .step (.divmod 19 26 (.lit 16384) (.reg 6)) 30 45,
  .step (.select .lt 18 (.lit 1) (.reg 19) (.reg 19) (.lit 1)) 31 31,
  .step (.cmp .lt (.reg 8) (.reg 4)) 32 44,
  .step (.bin .sub 21 (.reg 8) (.reg 1)) 33 33,
  .step (.bin .sub 22 (.reg 4) (.reg 8)) 34 34,
  .step (.select .lt 23 (.reg 21) (.reg 22) (.reg 21) (.reg 22)) 35 35,
  .step (.select .lt 20 (.reg 18) (.reg 23) (.reg 18) (.reg 23)) 36 36,
  .step (.bin .add 24 (.reg 1) (.reg 20)) 37 37,
  .step (.len 25 0) 38 38,
  .step (.cmp .eq (.reg 8) (.reg 25)) 39 41,
  .step (.extendWithin 0 (.reg 1) (.reg 24)) 40 45,
  .jump 42,
  .step (.copyWithin 0 (.reg 1) (.reg 24) (.reg 8)) 42 45,
  .step (.bin .add 8 (.reg 8) (.reg 20)) 43 43,
  .jump 31,
  .ret true,
  .ret false]

structure Writes (p : Checked) (q : CheckedProc) (w : Bool) where
  stride : UInt64
  prepare : Library.Worker p (Prepare.Prepares p)
  extend : Library.Worker p (fun q => PLift (Fill.Worker q w))
  body : Body q (code w stride prepare.target extend.target) 23

def Writes.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (w : Bool) :
    Option (Writes p q w) := do
  let .step (.set _ (.lit stride)) .. ← q.code[3]? | none
  let prepare ← Library.Worker.find? p q 15 (Prepare.read? p)
  let extend ← Library.Worker.find? p q 18 (Fill.worker? w)
  let proof ← body? q (code w stride prepare.target extend.target) 23
  return ⟨stride,prepare,extend,proof.down⟩

structure Vars where
  past : Option Value := none
  sum : Option Value := none
  size : Option Value := none
  stride : Option Value := none
  cursor : Option Value := none
  limit : Option Value := none
  short : Option Value := none
  target : Option Value := none
  length : Option Value := none
  current : Option Value := none
  bound : Option Value := none
  index : Option Value := none
  step : Option Value := none
  tmp : Option Value := none
  span : Option Value := none
  quantum : Option Value := none
  width : Option Value := none
  written : Option Value := none
  todo : Option Value := none
  fit : Option Value := none
  end_ : Option Value := none
  used : Option Value := none
  remainder : Option Value := none

def Vars.slots (v : Vars) (r : Request w) (xs : Array Value) : Slots :=
  #[some (.buffer r.cap xs),word r.first,word r.count,some r.value,
    v.past,v.sum,v.size,v.stride,v.cursor,v.limit,
    v.short,v.target,v.length,v.current,v.bound,v.index,
    v.step,v.tmp,v.span,v.quantum,v.width,v.written,v.todo,
    v.fit,v.end_,v.used,v.remainder]
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
