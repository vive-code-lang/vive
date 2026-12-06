-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Model

namespace ViveProofs.Codes.Lookup.Single

open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Single (Shape factor)

/-- The three table references are resolved in the selected graph.
    The directory, row and spelling accesses each have a refusal edge. -/
def code (t : Layout p) : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.cmp .le (.lit t.minLen) (.reg 2)) 2 47,
   .step (.cmp .le (.reg 2) (.lit t.maxLen)) 3 47,
   .step (.bin .sub 3 (.reg 2) (.lit t.shape.width.toUInt64)) 4 4,
   .step (.bin .shr 16 (.reg 3) (.lit 1)) 5 5,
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
   .step (.bin .add 9 (.reg 27) (.reg 33)) 25 25,
   .step (.bin .mul 28 (.reg 9) (.lit t.factor)) 26 26,
   .step (.bin .shr 10 (.reg 28) (.lit t.shape.shift.toUInt64)) 27 27,
   .step (.set 34 (.reg 10)) 28 28,
   .step (.call t.rows.name [] [34] []) 29 47,
   .step (.set 11 (.reg 34)) 30 30,
   .step (.bin .band 29 (.reg 34) (.lit t.sizeMask)) 31 31,
   .step (.cmp .eq (.reg 2) (.reg 29)) 32 47,
   .step (.bin .shr 12 (.reg 34) (.lit t.offsetShift)) 33 33,
   .step (.bin .add 13 (.reg 12) (.reg 2)) 34 34,
   .step (.set 14 (.lit 0)) 35 35,
   .step (.cmp .lt (.reg 12) (.reg 13)) 36 44,
   .step (.byteLoad 30 0 (.reg 14) .u8) 37 47,
   .step (.set 35 (.reg 12)) 38 38,
   .step (.call t.names.name [] [35] []) 39 47,
   .step (.set 31 (.reg 35)) 40 40,
   .step (.cmp .eq (.reg 30) (.reg 35)) 41 47,
   .step (.bin .add 14 (.reg 14) (.lit 1)) 42 42,
   .step (.bin .add 12 (.reg 12) (.lit 1)) 43 43,
   .jump 35,
   .step (.bin .shr 32 (.reg 34) (.lit t.shape.lengthBits.toUInt64)) 45 45,
   .step (.bin .band 1 (.reg 32) (.lit t.tagMask)) 46 46,
   .ret true,
   .ret false]

structure Kernel (p : Checked) (q : CheckedProc) extends Layout p where
  form : Library.Body q (code toLayout) 34
  bound : toLayout.bounded
  signature : callable q

def kernel? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (shape : Shape) : Option (Kernel p q) := do
  let table pc := Library.Worker.find? p q pc accessor?
  let layout : Layout p := ⟨shape,factor,← table 10,← table 28,← table 38⟩
  let form ← Library.body? q (code layout) 34
  if h : layout.bounded ∧ callable q then return ⟨layout,form.down,h.1,h.2⟩
  none

end ViveProofs.Codes.Lookup.Single
