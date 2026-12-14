-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Packet
import Vive.Core.Reference.Library.PackedKey.From.Packets
import Vive.Core.Reference.Library.PackedKey.From.Model

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine

private def first (zero : String) : List Instr :=
  [.step (.openWindow ⟨4,0,.reg 1,.reg 2,none⟩) 1 53,
   .step (.call zero [] [2, 5] []) 2 54,
   .step (.move 5 3) 3 3,
   .step (.unpack 3 [39, 40]) 4 4,
   .step (.len 7 4) 5 5,
   .step (.divmod 6 8 (.reg 7) (.lit 8)) 6 6,
   .step (.set 10 (.lit 0)) 7 7,
   .step (.cmp .lt (.reg 10) (.reg 6)) 8 14,
   .step (.set 9 (.reg 10)) 9 9,
   .step (.bin .mul 12 (.reg 10) (.lit 8)) 10 10,
   .step (.byteLoad 11 4 (.reg 12) .u64be) 11 55,
   .step (.store 39 (.reg 10) (.reg 11)) 12 56,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 13 13,
   .jump 7,
   .step (.len 14 4) 15 15,
   .step (.bin .band 13 (.reg 14) (.lit 7)) 16 16,
   .step (.cmp .eq (.reg 13) (.lit 0)) 57 17]

private def last : List Instr :=
  [.step (.len 36 4) 64 64,
   .step (.divmod 37 38 (.reg 36) (.lit 8)) 48 48,
   .step (.store 39 (.reg 37) (.reg 15)) 49 51,
   .step (.pack 3 [39, 40]) 50 50,
   .ret true,
   .step (.pack 3 [39, 40]) 52 52,
   .step (.drop 3) 53 53,
   .ret false,
   .step (.endLoans [4]) 53 53,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 49 49,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 51 51,
   .step (.endLoans [4]) 47 47]

def code (zero : String) := first zero ++ Suffix.block .store ++ last
theorem bound (c : Body q (code zero) 37) : Suffix.Bound .store q := by
  intro i inside
  rw [c.site]
  exact Suffix.middle (first zero) (Suffix.block .store) last i inside

structure Stroke where
  prev : Option Value := none
  pkt : Option Value := none
  start : Option Value := none
structure End where
  rem_ : Option Value := none
  length : Option Value := none
  last : Option Value := none
  extra : Suffix.State := {}
  len : Option Value := none
  slot : Option Value := none
  rest : Option Value := none
  closed : Bool := false

abbrev Live := {x : Input // x.valid}
def Live.part (x : Live) := x.val.part x.property
def Live.owner (x : Live) := x.val.r.mem.owners
def Live.carry (x : Live) (i : Nat) := x.part.carry x.owner i
def Live.out (x : Live) := x.val.args (some (ContentKey.stored (x.val.result x.property)))

def row (x : Live) (i : Nat) (data : Option Value) (k : Stroke := {}) (a : End := {})
    (v : Option Value := none) : Slots :=
  let r := x.part
  let loan := if a.closed then none else Bytes.view r.view
  let size := if v.isSome then none else word x.val.count
  ([Bytes.view x.val.r.view,word x.val.offset,word x.val.count,v,loan,none,word r.group.toUInt64,
    word r.len.toUInt64,word r.rem.toUInt64,k.prev,word i.toUInt64,k.pkt,k.start,a.rem_,a.length,a.last] ++
    a.extra.slots ++ [a.len,a.slot,a.rest,data,size]).toArray

def goal (p : Checked) (x : Live) (fuel : Nat) (f : Frame) :=
  Returns p x.part.policy fuel f x.part.mem true x.out x.part.mem

end Vive.Core.Reference.Library.PackedKey.From
