-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Packet

namespace Vive.Core.Reference.Library.PackedKey.BytesHash
open Machine

private def first (a : String) (no : Nat) : List Instr :=
  [.step (.len 3 0) 1 1,
   .step (.call a [] [3, 4] []) 2 61,
   .step (.set 5 (.lit 14695981039346656037)) 3 3,
   .step (.bin .xor 5 (.reg 5) (.reg 4)) 4 4,
   .step (.bin .mul 5 (.reg 5) (.lit 1099511628211)) 5 5,
   .step (.len 7 0) 6 6,
   .step (.divmod 6 8 (.reg 7) (.lit 8)) 7 no,
   .step (.set 10 (.lit 0)) 8 8,
   .step (.cmp .lt (.reg 10) (.reg 6)) 9 16,
   .step (.set 9 (.reg 10)) 10 10,
   .step (.bin .mul 12 (.reg 10) (.lit 8)) 11 11,
   .step (.byteLoad 11 0 (.reg 12) .u64be) 12 61,
   .step (.bin .xor 5 (.reg 5) (.reg 11)) 13 13,
   .step (.bin .mul 5 (.reg 5) (.lit 1099511628211)) 14 14,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 15 15,
   .jump 8,
   .step (.len 14 0) 17 17,
   .step (.bin .band 13 (.reg 14) (.lit 7)) 18 18,
   .step (.cmp .eq (.reg 13) (.lit 0)) 50 19]

private def last_ : List Instr :=
  [.step (.bin .xor 5 (.reg 5) (.reg 15)) 49 49,
   .step (.bin .mul 5 (.reg 5) (.lit 1099511628211)) 50 50,
   .step (.bin .xor 5 (.reg 5) (.reg 3)) 51 51,
   .step (.bin .mul 5 (.reg 5) (.lit 1099511628211)) 52 52,
   .step (.bin .shr 2 (.reg 5) (.lit 30)) 53 53,
   .step (.bin .xor 1 (.reg 5) (.reg 2)) 54 54,
   .step (.bin .mul 1 (.reg 1) (.lit 13787848793156543929)) 55 55,
   .step (.bin .shr 2 (.reg 1) (.lit 27)) 56 56,
   .step (.bin .xor 1 (.reg 1) (.reg 2)) 57 57,
   .step (.bin .mul 1 (.reg 1) (.lit 10723151780598845931)) 58 58,
   .step (.bin .shr 2 (.reg 1) (.lit 31)) 59 59,
   .step (.bin .xor 1 (.reg 1) (.reg 2)) 60 60,
   .ret true,
   .ret false]

def code (a : String) (no : Nat) := first a no ++ Suffix.block .digest ++ last_

theorem bound (c : Body q (code a no) 34) : Suffix.Bound .digest q := by
  intro i inside
  rw [c.site]
  exact Suffix.middle (first a no) (Suffix.block .digest) last_ i inside

structure Stroke where
  prev : Option Value := none
  value : Option Value := none
  offset : Option Value := none

def args (r : Query) (v : Option Value) := #[Bytes.view r.view,v]

def row (r : Query) (i : Nat) (s : UInt64) (k : Stroke := {})
    (tail_ len last result tmp : Option Value := none) (extra : Suffix.State := {}) : Slots :=
  ([Bytes.view r.view,result,tmp,word r.len.toUInt64,word r.width.toUInt64,word s,
    word r.group.toUInt64,word r.len.toUInt64,word r.rem.toUInt64,k.prev,word i.toUInt64,
    k.value,k.offset,tail_,len,last] ++ extra.slots).toArray

def out (r : Query) := args r (word (ContentKey.digest r.key))
def goal (p : Checked) (r : Query) (n : Nat) (f : Frame) :=
  Returns p r.policy n f r.mem true (out r) r.mem

end Vive.Core.Reference.Library.PackedKey.BytesHash
