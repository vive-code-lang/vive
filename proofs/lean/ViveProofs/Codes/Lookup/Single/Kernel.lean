-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Model

namespace ViveProofs.Codes.Lookup.Single

open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Single (Shape factor)

/-- PC and temporary offsets in the common verification suffix. -/
abbrev tailPC (byLength : Bool) (step : Nat) := (if byLength then 14 else 25) + step
abbrev temp (byLength : Bool) (i : Nat) := (if byLength then 19 else 28) + i
abbrev refused (byLength : Bool) := tailPC byLength 22
abbrev selectorPC (byLength : Bool) := if byLength then 8 else 12
abbrev localCount (byLength : Bool) := if byLength then 25 else 34

def completion (t : Layout p byLength) : List Instr :=
  let pc := tailPC byLength
  let r := temp byLength
  let stop := refused byLength
  [.step (.bin .mul (r 0) (.reg 9) (.lit t.factor)) (pc 1) (pc 1),
   .step (.bin .shr 10 (.reg (r 0)) (.lit t.shape.shift.toUInt64)) (pc 2) (pc 2),
   .step (.set (r 6) (.reg 10)) (pc 3) (pc 3),
   .step (.call t.rows.name [] [(r 6)] []) (pc 4) stop,
   .step (.set 11 (.reg (r 6))) (pc 5) (pc 5),
   .step (.bin .band (r 1) (.reg (r 6)) (.lit t.sizeMask)) (pc 6) (pc 6),
   .step (.cmp .eq (.reg 2) (.reg (r 1))) (pc 7) stop,
   .step (.bin .shr 12 (.reg (r 6)) (.lit t.offsetShift)) (pc 8) (pc 8),
   .step (.bin .add 13 (.reg 12) (.reg 2)) (pc 9) (pc 9),
   .step (.set 14 (.lit 0)) (pc 10) (pc 10),
   .step (.cmp .lt (.reg 12) (.reg 13)) (pc 11) (pc 19),
   .step (.byteLoad (r 2) 0 (.reg 14) .u8) (pc 12) stop,
   .step (.set (r 7) (.reg 12)) (pc 13) (pc 13),
   .step (.call t.names.name [] [(r 7)] []) (pc 14) stop,
   .step (.set (r 3) (.reg (r 7))) (pc 15) (pc 15),
   .step (.cmp .eq (.reg (r 2)) (.reg (r 7))) (pc 16) stop,
   .step (.bin .add 14 (.reg 14) (.lit 1)) (pc 17) (pc 17),
   .step (.bin .add 12 (.reg 12) (.lit 1)) (pc 18) (pc 18),
   .jump (pc 10),
   .step (.bin .shr (r 4) (.reg (r 6)) (.lit t.shape.lengthBits.toUInt64)) (pc 20) (pc 20),
   .step (.bin .band 1 (.reg (r 4)) (.lit t.tagMask)) (pc 21) (pc 21),
   .ret true,
   .ret false]

/-- The three table references are resolved in the selected graph.
    The directory, row and spelling accesses each have a refusal edge. -/
def code (t : Layout p byLength) : List Instr :=
  let stop := refused byLength
  let first : List Instr :=
    [.step (.len 2 0) 1 1,
     .step (.cmp .le (.lit t.minLen) (.reg 2)) 2 stop,
     .step (.cmp .le (.reg 2) (.lit t.maxLen)) 3 stop,
     .step (.bin .sub 3 (.reg 2) (.lit t.shape.width.toUInt64)) 4 4]
  let hash : List Instr := match byLength with
    | true =>
      [.step (.bin .sub 5 (.reg 2) (.lit t.minLen)) 5 5,
       .step (.set 24 (.reg 5)) 6 6,
       .step (.call t.selectors.name [] [24] []) 7 36,
       .step (.set 6 (.reg 24)) 8 8,
       .step (.bin .band 7 (.reg 24) (.lit t.shape.offsetMask.toUInt64)) 9 9,
       .step (.byteLoad 15 0 (.reg 7) t.window) 10 36,
       .step (.byteLoad 16 0 (.reg 3) t.window) 11 36,
       .step (.bin .mul 17 (.lit 8) (.reg 16)) 12 12,
       .step (.bin .add 18 (.reg 15) (.reg 17)) 13 13,
       .step (.bin .add 9 (.reg 18) (.reg 24)) 14 14]
    | false =>
      [.step (.bin .shr 16 (.reg 3) (.lit 1)) 5 5,
       .step (.byteLoad 15 0 (.reg 16) t.window) 6 47,
       .step (.bin .add 4 (.reg 2) (.reg 15)) 7 7,
       .step (.bin .mul 17 (.reg 4) (.lit t.factor)) 8 8,
       .step (.bin .shr 5 (.reg 17) (.lit t.shape.dirShift.toUInt64)) 9 9,
       .step (.set 33 (.reg 5)) 10 10,
       .step (.call t.selectors.name [] [33] []) 11 47,
       .step (.set 6 (.reg 33)) 12 12,
       .step (.bin .band 18 (.reg 33) (.lit 15)) 13 13,
       .step (.bin .mul 19 (.reg 3) (.reg 18)) 14 14,
       .step (.bin .shr 7 (.reg 19) (.lit 4)) 15 15,
       .step (.bin .shr 20 (.reg 33) (.lit 4)) 16 16,
       .step (.bin .mul 21 (.reg 3) (.reg 20)) 17 17,
       .step (.bin .shr 22 (.reg 21) (.lit 4)) 18 18,
       .step (.bin .sub 8 (.reg 3) (.reg 22)) 19 19,
       .step (.byteLoad 23 0 (.reg 7) t.window) 20 47,
       .step (.byteLoad 24 0 (.reg 8) t.window) 21 47,
       .step (.bin .mul 25 (.lit 211) (.reg 24)) 22 22,
       .step (.bin .add 26 (.reg 23) (.reg 25)) 23 23,
       .step (.bin .add 27 (.reg 26) (.reg 2)) 24 24,
       .step (.bin .add 9 (.reg 27) (.reg 33)) 25 25]
  first ++ hash ++ completion t

structure Kernel (p : Checked) (q : CheckedProc) (byLength : Bool) extends Layout p byLength where
  form : Library.Body q (code toLayout) (localCount byLength)
  bound : toLayout.bounded
  signature : callable q

abbrev Kernel.mode (_k : Kernel p q byLength) := byLength

abbrev Kernel.confirmPC (_k : Kernel p q byLength) := tailPC byLength
abbrev Kernel.reg (_k : Kernel p q byLength) := temp byLength

theorem Kernel.finishAt (k : Kernel p q byLength) (i : Nat) :
    q.code[tailPC byLength i]? = (completion k.toLayout)[i]? := by
  rw [k.form.site]
  cases byLength <;> simp [tailPC, code, Nat.add_comm, Nat.add_assoc, List.getElem?_cons_succ]

def kernel? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (shape : Shape) : Option (Kernel p q shape.byLength) := do
  let table pc := Library.Worker.find? p q pc accessor?
  let byLength := shape.byLength
  let layout : Layout p byLength := ⟨shape,factor,← table (selectorPC byLength-2),← table (tailPC byLength 3),← table (tailPC byLength 13)⟩
  let form ← Library.body? q (code layout) (localCount byLength)
  if h : layout.bounded ∧ callable q then return ⟨layout,form.down,h.1,h.2⟩
  none

end ViveProofs.Codes.Lookup.Single
