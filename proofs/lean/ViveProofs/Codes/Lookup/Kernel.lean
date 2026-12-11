-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Image
import Vive.Core.Optimize.TableScans.Lookup
import Vive.Core.Reference.Library.Call

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

structure Accessor (q : CheckedProc) extends TableScans.Lookup q where
  vacant : VacantLocals q 0

def accessor? (q : CheckedProc) : Option (Accessor q) := do
  let lookup ← TableScans.lookup? q
  if h : VacantLocals q 0 then return ⟨lookup,h⟩
  none

abbrev Table (p : Checked) := Library.Worker p Accessor

def Table.words (w : Table p) := w.cert.table.words

structure Layout (p : Checked) where
  longest : UInt64
  mask : UInt64
  names : Table p
  offsets : Table p
  tags : Table p
  buckets : Table p

def Layout.image (t : Layout p) : Image :=
  ⟨t.longest,t.mask,t.names.words,t.offsets.words,t.tags.words,t.buckets.words⟩

/-- Instruction template for the generated `CodeLookup` family.
    Every call targets one of the actual graph's four literal tables. -/
def code (t : Layout p) : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.cmp .lt (.lit 0) (.reg 2)) 2 82,
   .step (.cmp .le (.reg 2) (.lit t.longest)) 3 82,
   .step (.bin .mul 11 (.reg 2) (.lit 257)) 4 4,
   .step (.byteLoad 12 0 (.lit 0) .u8) 5 82,
   .step (.bin .mul 13 (.reg 12) (.lit 131)) 6 6,
   .step (.bin .add 14 (.reg 11) (.reg 13)) 7 7,
   .step (.bin .shr 16 (.reg 2) (.lit 1)) 8 8,
   .step (.byteLoad 15 0 (.reg 16) .u8) 9 82,
   .step (.bin .mul 17 (.reg 15) (.lit 17)) 10 10,
   .step (.bin .add 18 (.reg 14) (.reg 17)) 11 11,
   .step (.bin .sub 20 (.reg 2) (.lit 1)) 12 12,
   .step (.byteLoad 19 0 (.reg 20) .u8) 13 82,
   .step (.bin .add 21 (.reg 18) (.reg 19)) 14 14,
   .step (.bin .band 3 (.reg 21) (.lit t.mask)) 15 15,
   .step (.set 36 (.reg 3)) 16 16,
   .step (.call t.buckets.name [] [36] []) 17 82,
   .step (.set 4 (.reg 36)) 18 18,
   .step (.bin .add 22 (.reg 3) (.lit 1)) 19 19,
   .step (.set 37 (.reg 22)) 20 20,
   .step (.call t.buckets.name [] [37] []) 21 82,
   .step (.set 5 (.reg 37)) 22 22,
   .step (.cmp .lt (.reg 4) (.reg 5)) 23 82,
   .step (.bin .add 23 (.reg 4) (.reg 5)) 24 24,
   .step (.bin .shr 6 (.reg 23) (.lit 1)) 25 25,
   .step (.set 38 (.reg 6)) 26 26,
   .step (.call t.offsets.name [] [38] []) 27 82,
   .step (.set 24 (.reg 38)) 28 28,
   .step (.bin .add 25 (.reg 38) (.lit 7)) 29 29,
   .step (.bin .band 7 (.reg 25) (.lit 0xfffffffffffffff8)) 30 30,
   .step (.bin .add 27 (.reg 6) (.lit 1)) 31 31,
   .step (.set 39 (.reg 27)) 32 32,
   .step (.call t.offsets.name [] [39] []) 33 82,
   .step (.set 26 (.reg 39)) 34 34,
   .step (.bin .sub 8 (.reg 39) (.reg 7)) 35 35,
   .step (.cmp .lt (.reg 2) (.reg 8)) 36 37,
   .jump 78,
   .step (.cmp .lt (.reg 8) (.reg 2)) 38 39,
   .jump 80,
   .step (.bin .shr 28 (.reg 7) (.lit 3)) 40 40,
   .step (.cmp .lt (.reg 2) (.lit 8)) 41 52,
   .step (.set 9 (.lit 0)) 42 42,
   .step (.set 29 (.reg 2)) 43 43,
   .step (.set 31 (.lit 0)) 44 44,
   .step (.cmp .lt (.reg 31) (.reg 2)) 45 51,
   .step (.set 30 (.reg 31)) 46 46,
   .step (.bin .shl 32 (.reg 9) (.lit 8)) 47 47,
   .step (.byteLoad 33 0 (.reg 31) .u8) 48 82,
   .step (.bin .bor 9 (.reg 32) (.reg 33)) 49 49,
   .step (.bin .add 31 (.reg 31) (.lit 1)) 50 50,
   .jump 44,
   .jump 67,
   .step (.set 34 (.lit 0)) 53 53,
   .step (.bin .sub 35 (.reg 2) (.lit 8)) 54 54,
   .step (.cmp .lt (.reg 34) (.reg 35)) 55 66,
   .step (.byteLoad 9 0 (.reg 34) .u64be) 56 82,
   .step (.set 40 (.reg 28)) 57 57,
   .step (.call t.names.name [] [40] []) 58 82,
   .step (.set 10 (.reg 40)) 59 59,
   .step (.cmp .lt (.reg 9) (.reg 40)) 60 61,
   .jump 78,
   .step (.cmp .lt (.reg 40) (.reg 9)) 62 63,
   .jump 80,
   .step (.bin .add 28 (.reg 28) (.lit 1)) 64 64,
   .step (.bin .add 34 (.reg 34) (.lit 8)) 65 65,
   .jump 54,
   .step (.byteLoad 9 0 (.reg 35) .u64be) 67 82,
   .step (.set 41 (.reg 28)) 68 68,
   .step (.call t.names.name [] [41] []) 69 82,
   .step (.set 10 (.reg 41)) 70 70,
   .step (.cmp .lt (.reg 9) (.reg 41)) 71 72,
   .jump 78,
   .step (.cmp .lt (.reg 41) (.reg 9)) 73 74,
   .jump 80,
   .step (.set 42 (.reg 6)) 75 75,
   .step (.call t.tags.name [] [42] []) 76 82,
   .step (.set 1 (.reg 42)) 77 77,
   .ret true,
   .step (.set 5 (.reg 6)) 79 79,
   .jump 22,
   .step (.bin .add 4 (.reg 6) (.lit 1)) 81 81,
   .jump 22,
   .ret false]

/-- Endpoints in the bucket table fit in half a machine word's range,
    so midpoint addition is exact. -/
def Layout.bounded (t : Layout p) : Prop :=
  ∀ x ∈ t.buckets.words.toList, x.toNat < 2^63

instance (t : Layout p) : Decidable t.bounded := by unfold Layout.bounded; infer_instance

def callable (q : CheckedProc) : Prop :=
  q.decl.nativeLeaf.isSome = false ∧ q.decl.args.map (fun a => (a.ty,a.live)) = [(.bytes,true),(.word,false)]

instance (q : CheckedProc) : Decidable (callable q) := by unfold callable; infer_instance

structure Kernel (p : Checked) (q : CheckedProc) extends Layout p where
  form : Library.Body q (code toLayout) 41
  bound : toLayout.bounded
  signature : callable q

def kernel? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let some (.step (.cmp .le _ (.lit longest)) ..) := (q.code[2]? : Option Instr) | none
  let some (.step (.bin .band _ _ (.lit mask)) ..) := (q.code[14]? : Option Instr) | none
  let table pc := Library.Worker.find? p q pc accessor?
  let layout : Layout p := ⟨longest,mask,← table 57,← table 26,← table 75,← table 16⟩
  let form ← Library.body? q (code layout) 41
  if h : layout.bounded ∧ callable q then return ⟨layout,form.down,h.1,h.2⟩
  none

end ViveProofs.Codes.Lookup
