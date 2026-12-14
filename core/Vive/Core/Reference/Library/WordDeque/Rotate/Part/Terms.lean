-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.State
import Vive.Core.Reference.Library.Adapter.Formula

/-! Arithmetic expressions read from the checked interval worker. -/
namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open Adapter
variable {α : Type} [Resident α]

inductive InputWord where | prior | len | cap | left | right | head | rest
  deriving DecidableEq
def Run.value (r : Run α) : InputWord → UInt64
  | .prior => r.initial | .len => r.deq.len.toUInt64 | .cap => r.deq.cap.toUInt64
  | .left => r.a | .right => r.b | .head => r.deq.head.toUInt64 | .rest => r.rest.toUInt64

inductive Function where | min | max | end_ | wrap
  deriving DecidableEq
def Function.eval : Function → UInt64 → UInt64 → UInt64
  | .min,x,y => if IR.Cmp.lt.eval x y then x else y
  | .max,x,y => if IR.Cmp.lt.eval x y then y else x
  | .end_,x,y => if IR.Cmp.eq.eval x 0 then y else x
  | .wrap,x,y => DequeRead.wrapped x y

abbrev Term := Formula InputWord Function
namespace Term
def eval (r : Run α) := Formula.evalWith r.value Function.eval
def head : Term := .var .head
def cap : Term := .var .cap
def len : Term := .var .len
def least (x y : Term) : Term := .invoke .min x y
def wrap (x : Term) : Term := .invoke .wrap x cap
def prior := (Formula.invoke .end_ head cap) - 1
def other (d : Operation) := wrap ((if d=.left then head else prior)+len)
def room : Operation → Term
  | .left => cap - Formula.invoke .max head (other .left)
  | .right => least (other .right) prior + 1
def size (d : Operation) := least (.var .rest) (room d)
def stop : Operation → Term | .left => head + size .left | .right => other .right + 1
def first : Operation → Term | .left => head | .right => stop .right - size .right
def dest : Operation → Term | .left => other .left | .right => prior + 1 - size .right
def next : Operation → Term | .left => wrap (stop .left) | .right => dest .right

variable (r : Run α)
theorem sub (a b : Term) : eval r (a-b) = eval r a - eval r b := Formula.evalWith_binary ..
theorem one : eval r 1 = 1 := rfl

theorem minimum {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size) :
    Function.min.eval a.toUInt64 b.toUInt64 = (min a b).toUInt64 := by
  simp only [Function.eval,cmp_lt ha hb,decide_eq_true_eq]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

theorem maximum {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size) :
    Function.max.eval a.toUInt64 b.toUInt64 = (max a b).toUInt64 := by
  simp only [Function.eval,cmp_lt ha hb,decide_eq_true_eq]
  split
  · rw [Nat.max_eq_right (by omega)]
  · rw [Nat.max_eq_left (by omega)]

theorem previous : eval r prior = r.deq.prior.toUInt64 := by
  let v := r.deq
  have pos : 0 < v.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) r.spare
  have top : v.head < v.cap := r.valid.inside pos
  have fit : v.cap < 2^64 := r.valid.word
  rw [prior,sub,one]
  change (if IR.Cmp.eq.eval v.head.toUInt64 0 then v.cap.toUInt64 else v.head.toUInt64)-1 = _
  rw [isZero (by omega : v.head < 2^64)]
  have eq : v.prior = (if v.head=0 then v.cap else v.head)-1 := by
    unfold Ring.prior Ring.pos Cycle.after;split <;> split <;> omega
  change _ = v.prior.toUInt64
  rw [eq]
  simp only [decide_eq_true_eq]
  split
  · exact word_sub (by omega : 1 ≤ v.cap)
  · exact word_sub (by omega : 1 ≤ v.head)

theorem tail : eval r (other .left) = (toPos .left r.deq).toUInt64 := by
  change DequeRead.wrapped (r.deq.head.toUInt64+r.deq.len.toUInt64) r.deq.cap.toUInt64 = _
  rw [←UInt64.ofNat_add,r.valid.wrap _ r.valid.bound];rfl

theorem last (active : 0 < r.deq.len) : eval r (other .right) = (fromPos .right r.deq).toUInt64 := by
  have a := r.valid.bound
  have b := r.valid.fits
  have low : r.deq.prior < r.deq.cap := r.valid.position (by omega)
  change DequeRead.wrapped (eval r prior+r.deq.len.toUInt64) r.deq.cap.toUInt64 = _
  rw [previous,←UInt64.ofNat_add,wrapped (by omega) r.valid.word,prev r.valid active]

end Term
end Vive.Core.Reference.Library.WordDeque.Rotate.Part
