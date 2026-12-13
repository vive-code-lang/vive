-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Model

/-! Check the actual cut and extension workers. The specialization
    supplies the storage width as a literal. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Collection.Dense.Batch

def copySeed (w : Bool) : Op :=
  if w then .set 21 (.reg 3) else .scalar 21 (.copy 3)

def code (w : Bool) (stride : UInt64) (prepare extend : String) : List Instr := [
  .step (.bin .add 5 (.reg 1) (.reg 2)) 1 1,
  .step (.cmp .le (.reg 1) (.reg 5)) 2 52,
  .step (.set 4 (.reg 5)) 3 3,
  .step (.set 7 (.lit stride)) 4 4,
  .step (.select .lt 6 (.lit 1) (.reg 7) (.reg 7) (.lit 1)) 5 5,
  .step (.cmp .eq (.reg 6) (.lit 1)) 8 6,
  .step (.divmod 10 11 (.lit 2048) (.reg 6)) 7 52,
  .step (.cmp .le (.reg 2) (.reg 10)) 8 10,
  .step (.set 9 (.lit 1)) 9 9,
  .jump 11,
  .step (.set 9 (.lit 0)) 11 11,
  .step (.set 8 (.reg 9)) 12 12,
  .step (.cmp .eq (.reg 9) (.lit 0)) 15 13,
  .step (.set 12 (.reg 5)) 14 14,
  .jump 18,
  .step (.divmod 13 14 (.lit 256) (.reg 6)) 16 52,
  .step (.select .lt 15 (.lit 1) (.reg 13) (.reg 13) (.lit 1)) 17 17,
  .step (.bin .add 12 (.reg 1) (.reg 15)) 18 18,
  .step (.len 16 0) 19 19,
  .step (.cmp .lt (.reg 16) (.reg 5)) 20 21,
  .step (.call prepare [] [0, 1, 4] []) 21 52,
  .step (.len 17 0) 22 22,
  .step (.cmp .lt (.reg 17) (.reg 12)) 23 25,
  .step (.call extend [] [0, 12, 3] []) 24 52,
  .jump 34,
  .step (.set 18 (.reg 12)) 26 26,
  .step (.set 20 (.reg 1)) 27 27,
  .step (.cmp .lt (.reg 20) (.reg 12)) 28 34,
  .step (.set 19 (.reg 20)) 29 29,
  .step (copySeed w) 30 30,
  .step (.exchange 0 (.reg 20) 21) 31 52,
  .step (.clear 21) 32 32,
  .step (.bin .add 20 (.reg 20) (.lit 1)) 33 33,
  .jump 27,
  .step (.cmp .eq (.reg 9) (.lit 0)) 36 35,
  .ret true,
  .step (.divmod 23 24 (.lit 16384) (.reg 6)) 37 52,
  .step (.select .lt 22 (.lit 1) (.reg 23) (.reg 23) (.lit 1)) 38 38,
  .step (.cmp .lt (.reg 12) (.reg 4)) 39 51,
  .step (.bin .sub 26 (.reg 12) (.reg 1)) 40 40,
  .step (.bin .sub 27 (.reg 4) (.reg 12)) 41 41,
  .step (.select .lt 28 (.reg 26) (.reg 27) (.reg 26) (.reg 27)) 42 42,
  .step (.select .lt 25 (.reg 22) (.reg 28) (.reg 22) (.reg 28)) 43 43,
  .step (.bin .add 29 (.reg 1) (.reg 25)) 44 44,
  .step (.len 30 0) 45 45,
  .step (.cmp .eq (.reg 12) (.reg 30)) 46 48,
  .step (.extendWithin 0 (.reg 1) (.reg 29)) 47 52,
  .jump 49,
  .step (.copyWithin 0 (.reg 1) (.reg 29) (.reg 12)) 49 52,
  .step (.bin .add 12 (.reg 12) (.reg 25)) 50 50,
  .jump 38,
  .ret true,
  .ret false]

structure Writes (p : Checked) (q : CheckedProc) (w : Bool) where
  stride : UInt64
  prepare : Library.Worker p (Prepare.Prepares p)
  extend : Library.Worker p (fun q => PLift (Fill.Worker q w))
  body : Body q (code w stride prepare.name extend.name) 27

def Writes.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (w : Bool) :
    Option (Writes p q w) := do
  let .step (.set _ (.lit stride)) .. ← q.code[3]? | none
  let prepare ← Library.Worker.find? p q 20 (Prepare.read? p)
  let extend ← Library.Worker.find? p q 23 (Fill.worker? w)
  let proof ← body? q (code w stride prepare.name extend.name) 27
  return ⟨stride,prepare,extend,proof.down⟩

structure Vars where
  past : Option Value := none
  sum : Option Value := none
  size : Option Value := none
  stride : Option Value := none
  direct : Option Value := none
  flag : Option Value := none
  limit : Option Value := none
  remainder : Option Value := none
  cursor : Option Value := none
  short : Option Value := none
  rest : Option Value := none
  target : Option Value := none
  length : Option Value := none
  current : Option Value := none
  bound : Option Value := none
  index : Option Value := none
  step : Option Value := none
  tmp : Option Value := none
  span : Option Value := none
  quantum : Option Value := none
  residue : Option Value := none
  width : Option Value := none
  written : Option Value := none
  todo : Option Value := none
  fit : Option Value := none
  end_ : Option Value := none
  used : Option Value := none

def Vars.slots (v : Vars) (r : Request w) (xs : Array Value) : Slots :=
  #[some (.buffer r.cap xs),word r.first,word r.count,some r.value,
    v.past,v.sum,v.size,v.stride,v.direct,v.flag,v.limit,v.remainder,
    v.cursor,v.short,v.rest,v.target,v.length,v.current,v.bound,v.index,
    v.step,v.tmp,v.span,v.quantum,v.residue,v.width,v.written,v.todo,
    v.fit,v.end_,v.used]
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
