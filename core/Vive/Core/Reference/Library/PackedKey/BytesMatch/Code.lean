-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Model

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine

private def first : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[1]⟩)) 1 1,
   .step (.len 4 1) 2 2,
   .step (.cmp .eq (.reg 3) (.reg 4)) 5 3,
   .step (.scalar 2 (.boolSet false)) 4 4,
   .ret true,
   .step (.len 5 1) 6 6,
   .step (.bin .shr 5 (.reg 5) (.lit 3)) 7 7,
   .step (.set 7 (.lit 0)) 8 8,
   .step (.cmp .lt (.reg 7) (.reg 5)) 9 20,
   .step (.set 6 (.reg 7)) 10 10,
   .step (.bin .mul 9 (.reg 7) (.lit 8)) 11 11,
   .step (.byteLoad 8 1 (.reg 9) .u64be) 12 62,
   .step (.borrow 11 0 ⟨true,[0]⟩) 13 13,
   .step (.load 10 11 (.reg 7)) 14 63,
   .step (.drop 11) 15 15,
   .step (.cmp .eq (.reg 10) (.reg 8)) 18 16,
   .step (.scalar 2 (.boolSet false)) 17 17,
   .ret true,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 19 19,
   .jump 8,
   .step (.len 13 1) 21 21,
   .step (.bin .band 12 (.reg 13) (.lit 7)) 22 22,
   .step (.cmp .eq (.reg 12) (.lit 0)) 60 23]

private def last_ : List Instr :=
  [.step (.borrow 36 0 ⟨true,[0]⟩) 53 53,
   .step (.len 37 1) 54 54,
   .step (.bin .shr 37 (.reg 37) (.lit 3)) 55 55,
   .step (.load 35 36 (.reg 37)) 56 64,
   .step (.drop 36) 57 57,
   .step (.cmp .eq (.reg 35) (.reg 14)) 60 58,
   .step (.scalar 2 (.boolSet false)) 59 59,
   .ret true,
   .step (.scalar 2 (.boolSet true)) 61 61,
   .ret true,
   .ret false,
   .step (.endLoans [11]) 62 62,
   .step (.endLoans [36]) 62 62]

def code := first ++ Suffix.block .compare ++ last_

theorem bound (c : Body q code 35) : Suffix.Bound .compare q := by
  intro i inside
  rw [c.site]
  exact Suffix.middle first (Suffix.block .compare) last_ i inside

structure Stroke where
  prev : Option Value := none
  value : Option Value := none
  offset : Option Value := none
  read : Option Value := none
structure End where
  rem_ : Option Value := none
  length : Option Value := none
  value : Option Value := none
  read : Option Value := none
  loan : Option Value := none
  group : Option Value := none
  extra : Suffix.State := {}

def args (x : Input) (v : Option Value) := #[some (ContentKey.view x.k),Bytes.view x.r.view,v]
def row (x : Input) (i : Nat) (k : Stroke := {}) (a : End := {})
    (loan result : Option Value := none) : Slots :=
  let n := word x.r.len.toUInt64
  ([some (ContentKey.view x.k),Bytes.view x.r.view,result,word x.k.size,n,word x.r.group.toUInt64,
    k.prev,word i.toUInt64,k.value,k.offset,k.read,loan,
    a.rem_,a.length,a.value] ++ a.extra.slots ++ [a.read,a.loan,a.group]).toArray
def out (x : Input) := args x (word x.value)
def goal (p : Checked) (x : Input) (n : Nat) (f : Frame) :=
  Returns p x.r.policy n f x.r.mem true (out x) x.r.mem

variable {p : Checked} {q : CheckedProc}
theorem result (x : Input) (k : Stroke) (a : End) (i : Nat) (v : Bool) (e : x.value=if v then 1 else 0)
    (test : q.code[pc]?=some (.step (.scalar 2 (.boolSet v)) next next)) (last : q.code[next]?=some (.ret true)) :
    goal p x 2 ⟨q,pc,row x i k a⟩ := by
  let f := row x i k a
  let g := row x i k a none (word (if v then 1 else 0))
  have set_ : runOp x.r.policy f x.r.mem (.scalar 2 (.boolSet v))=.ok ⟨true,g,x.r.mem⟩ := rfl
  unfold goal out
  rw [e]
  exact ⟨g,(step test set_).trans (ret last),rfl⟩

end Vive.Core.Reference.Library.PackedKey.BytesMatch
