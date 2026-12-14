-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Digest.Model
import Vive.Core.Reference.Library.PackedKey.Suffix.Code

namespace Vive.Core.Reference.Library.BytePool.Digest
open PackedKey Machine

private def first : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.cmp .eq (.reg 2) (.lit 0)) 2 4,
   .step (.set 1 (.lit 0)) 3 3,
   .ret true,
   .step (.cmp .lt (.reg 2) (.lit 8)) 5 36]

private def last_ : List Instr :=
  [.step (.bin .bor 1 (.reg 4) (.reg 2)) 35 35,
   .ret true,
   .step (.bin .sub 26 (.reg 2) (.lit 8)) 37 37,
   .step (.byteLoad 25 0 (.reg 26) .u64le) 38 56,
   .step (.bin .xor 4 (.reg 25) (.reg 2)) 39 39,
   .step (.bin .sub 28 (.reg 2) (.lit 1)) 40 40,
   .step (.bin .shr 27 (.reg 28) (.lit 3)) 41 41,
   .step (.set 29 (.lit factor)) 42 42,
   .step (.set 30 (.reg 27)) 43 43,
   .step (.set 31 (.lit 0)) 44 44,
   .step (.cmp .lt (.reg 31) (.reg 27)) 45 54,
   .step (.cmp .le (.reg 31) (.lit 2305843009213693951)) 46 56,
   .step (.bin .mul 33 (.reg 31) (.lit 8)) 47 47,
   .step (.byteLoad 32 0 (.reg 33) .u64le) 48 56,
   .step (.bin .mulHi 3 (.reg 4) (.reg 29)) 49 49,
   .step (.bin .mul 34 (.reg 4) (.reg 29)) 50 50,
   .step (.bin .xor 35 (.reg 34) (.reg 3)) 51 51,
   .step (.bin .xor 4 (.reg 35) (.reg 32)) 52 52,
   .step (.bin .add 31 (.reg 31) (.lit 1)) 53 53,
   .jump 44,
   .step (.set 1 (.reg 4)) 55 55,
   .ret true,.ret false]

def code := first ++ Suffix.block .ordinal ++ last_

theorem bound (c : Body q code 34) : Suffix.Bound .ordinal q := by
  intro i inside
  rw [c.site]
  exact Suffix.middle first (Suffix.block .ordinal) last_ i inside

def args (r : Query) (v : Option Value) := #[Bytes.view r.view,v]
def out (r : Query) := args r (word (hash r))
def goal (p : Checked) (r : Query) (n : Nat) (f : Frame) :=
  Returns p r.policy n f r.mem true (out r) r.mem
def start (r : Query) := ([Bytes.view r.view,none,word r.len.toUInt64] ++ List.replicate 33 none).toArray

structure Stroke where
  high : Option Value := none
  cell : Option Value := none
  pos : Option Value := none
  low : Option Value := none
  product : Option Value := none

def row (r : Query) (i : Nat) (key : UInt64) (k : Stroke) : Slots :=
  ([Bytes.view r.view,none,word r.len.toUInt64,k.high,word key] ++ List.replicate 20 none ++
    [word (chunk r (r.len-8)),word (r.len-8).toUInt64,word (count r).toUInt64,
     word (r.len-1).toUInt64,word factor,word (count r).toUInt64,word i.toUInt64,
     k.cell,k.pos,k.low,k.product]).toArray

end Vive.Core.Reference.Library.BytePool.Digest
