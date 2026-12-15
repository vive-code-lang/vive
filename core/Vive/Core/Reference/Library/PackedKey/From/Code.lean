-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Packet
import Vive.Core.Reference.Library.PackedKey.From.Packets
import Vive.Core.Reference.Library.PackedKey.From.Model

namespace Vive.Core.Reference.Library.PackedKey.From
open Machine

private def first (name : String) : List Instr :=
  [.step (.openWindow ⟨4,0,.reg 1,.reg 2,none⟩) 1 52,
   .step (.call name [] [2, 6] []) 2 2,
   .step (.alloc 5 (.reg 6)) 3 53,
   .step (.set 7 (.reg 2)) 4 4,
   .step (.len 8 4) 5 5,
   .step (.bin .shr 8 (.reg 8) (.lit 3)) 6 6,
   .step (.set 10 (.lit 0)) 7 7,
   .step (.cmp .lt (.reg 10) (.reg 8)) 8 14,
   .step (.set 9 (.reg 10)) 9 9,
   .step (.bin .mul 12 (.reg 10) (.lit 8)) 10 10,
   .step (.byteLoad 11 4 (.reg 12) .u64be) 11 54,
   .step (.store 5 (.reg 10) (.reg 11)) 12 55,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 13 13,
   .jump 7,
   .step (.len 14 4) 15 15,
   .step (.bin .band 13 (.reg 14) (.lit 7)) 16 16,
   .step (.cmp .eq (.reg 13) (.lit 0)) 56 17]

private def last : List Instr :=
  [.step (.len 36 4) 63 63,
   .step (.bin .shr 36 (.reg 36) (.lit 3)) 48 48,
   .step (.store 5 (.reg 36) (.reg 15)) 49 51,
   .step (.pack 3 [5, 7]) 50 50,
   .ret true,
   .step (.drop 5) 52 52,
   .ret false,
   .step (.endLoans [4]) 52 52,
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

def code (name : String) := first name ++ Suffix.block .store ++ last
theorem bound (c : Body q (code name) 33) : Suffix.Bound .store q := by
  intro i inside
  rw [c.site]
  exact Suffix.middle (first name) (Suffix.block .store) last i inside

structure Stroke where
  prev : Option Value := none
  pkt : Option Value := none
  start : Option Value := none
structure End where
  rem_ : Option Value := none
  length : Option Value := none
  last : Option Value := none
  extra : Suffix.State := {}
  slot : Option Value := none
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
  ([Bytes.view x.val.r.view,word x.val.offset,word x.val.count,v,loan,data,
    word x.val.request.groups.toUInt64,size,word r.group.toUInt64,
    k.prev,word i.toUInt64,k.pkt,k.start,a.rem_,a.length,a.last] ++
    a.extra.slots ++ [a.slot]).toArray

def goal (p : Checked) (x : Live) (fuel : Nat) (f : Frame) :=
  Returns p x.part.policy fuel f x.part.mem true x.out x.part.mem

end Vive.Core.Reference.Library.PackedKey.From
