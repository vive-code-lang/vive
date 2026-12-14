-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Model

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine

private def first : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[1]⟩)) 1 1,
   .step (.len 4 1) 2 2,
   .step (.cmp .eq (.reg 3) (.reg 4)) 5 3,
   .step (.set 2 (.lit 0)) 4 4,
   .ret true,
   .step (.len 6 1) 6 6,
   .step (.divmod 5 7 (.reg 6) (.lit 8)) 7 7,
   .step (.set 9 (.lit 0)) 8 8,
   .step (.cmp .lt (.reg 9) (.reg 5)) 9 20,
   .step (.set 8 (.reg 9)) 10 10,
   .step (.bin .mul 11 (.reg 9) (.lit 8)) 11 11,
   .step (.byteLoad 10 1 (.reg 11) .u64be) 12 62,
   .step (.borrow 13 0 ⟨true,[0]⟩) 13 13,
   .step (.load 12 13 (.reg 9)) 14 63,
   .step (.drop 13) 15 15,
   .step (.cmp .eq (.reg 12) (.reg 10)) 18 16,
   .step (.set 2 (.lit 0)) 17 17,
   .ret true,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 19 19,
   .jump 8,
   .step (.len 15 1) 21 21,
   .step (.bin .band 14 (.reg 15) (.lit 7)) 22 22,
   .step (.cmp .eq (.reg 14) (.lit 0)) 60 23]

private def last_ : List Instr :=
  [.step (.borrow 38 0 ⟨true,[0]⟩) 53 53,
   .step (.len 39 1) 54 54,
   .step (.divmod 40 41 (.reg 39) (.lit 8)) 55 55,
   .step (.load 37 38 (.reg 40)) 56 64,
   .step (.drop 38) 57 57,
   .step (.cmp .eq (.reg 37) (.reg 16)) 60 58,
   .step (.set 2 (.lit 0)) 59 59,
   .ret true,
   .step (.set 2 (.lit 1)) 61 61,
   .ret true,
   .ret false,
   .step (.endLoans [13]) 62 62,
   .step (.endLoans [38]) 62 62]

def code := first ++ Suffix.block .compare ++ last_

theorem bound (c : Body q code 39) : Suffix.Bound .compare q := by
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
  len : Option Value := none
  group : Option Value := none
  rest : Option Value := none
  extra : Suffix.State := {}

def args (x : Input) (v : Option Value) := #[some (ContentKey.view x.k),Bytes.view x.r.view,v]
def row (x : Input) (i : Nat) (k : Stroke := {}) (a : End := {})
    (loan result : Option Value := none) : Slots :=
  let n := word x.r.len.toUInt64
  ([some (ContentKey.view x.k),Bytes.view x.r.view,result,word x.k.size,n,word x.r.group.toUInt64,
    n,word x.r.rem.toUInt64,k.prev,word i.toUInt64,k.value,k.offset,k.read,loan,
    a.rem_,a.length,a.value] ++ a.extra.slots ++ [a.read,a.loan,a.len,a.group,a.rest]).toArray
def out (x : Input) := args x (word x.value)
def goal (p : Checked) (x : Input) (n : Nat) (f : Frame) :=
  Returns p x.r.policy n f x.r.mem true (out x) x.r.mem

variable {p : Checked} {q : CheckedProc}
theorem result (x : Input) (k : Stroke) (a : End) (i : Nat) (e : x.value=v)
    (test : q.code[pc]?=some (.step (.set 2 (.lit v)) next next)) (last : q.code[next]?=some (.ret true)) :
    goal p x 2 ⟨q,pc,row x i k a⟩ := by
  let f := row x i k a
  let g := row x i k a none (word v)
  have set_ : runOp x.r.policy f x.r.mem (.set 2 (.lit v))=.ok ⟨true,g,x.r.mem⟩ := rfl
  unfold goal out
  rw [e]
  exact ⟨g,(step test set_).trans (ret last),rfl⟩

end Vive.Core.Reference.Library.PackedKey.BytesMatch
