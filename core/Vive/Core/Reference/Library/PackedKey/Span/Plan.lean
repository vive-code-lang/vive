-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Span.Model
import Vive.Core.Reference.Library.PackedKey.Blend.Model

namespace Vive.Core.Reference.Library.PackedKey.Span
open Adapter
inductive Arg where | index | amount | left | right deriving DecidableEq
abbrev F := Formula Arg
def index : F := .var .index
def size : F := .var .amount
def slot := index >>> 3
def offset := index &&& 7
def room := 8-offset
def shift := Formula.binary .mul 8 offset
def value (two : Bool) : F :=
  let leading := .var .left <<< shift
  if two then leading ||| (.var .right >>> (64-shift)) else leading

def env (x : Input) : Env Arg Unit where
  scalar
    | .index => x.i | .amount => x.count | .left => x.left | .right => x.right
  object _ := .reference x.k.data.owner
  policy := x.policy
  memory _ := x.mem
def eval (x : Input) (f : F) := f.eval (env x).scalar

def tree : Formula.Tree Arg Bool :=
  .branch ⟨.eq,offset,0⟩ (.leaf false) (.branch ⟨.lt,room,size⟩ (.leaf true) (.leaf false))
abbrev Given := Formula.Input env tree
abbrev world (b : tree.Leaf) := Formula.world env tree b
theorem pos (x : Input) : eval x slot=x.slot.toUInt64 := Element.position x.toInput
theorem next (x : Input) : eval x (slot+1)=(x.slot+1).toUInt64 := by
  change eval x slot+1=_
  rw [pos];exact (UInt64.ofNat_add ..).symm
theorem low (x : Input) : eval x offset=x.skip.toUInt64 := by
  change x.i &&& 7=(x.i.toNat%8).toUInt64
  simpa using Extent.tailSize x.i.toNat x.i.toNat_lt

theorem chosen (x : Given b) : b.out=decide x.val.two := by
  have k : x.val.skip<8 := Nat.mod_lt _ (by decide)
  have eq := Formula.chosen x
  change b.out=(if eval x.val offset==0 then false else if decide (8-eval x.val offset<x.val.count) then true else false) at eq
  rw [eq,low,show 8-x.val.skip.toUInt64=(8-x.val.skip).toUInt64 from (UInt64.ofNat_sub (Nat.le_of_lt k)).symm]
  simp only [decide_eq_true_eq,beq_iff_eq,UInt64.lt_iff_toNat_lt,←UInt64.toNat_inj,
    UInt64.toNat_ofNat_of_lt' (show x.val.skip<2^64 by omega),
    UInt64.toNat_ofNat_of_lt' (show 8-x.val.skip<2^64 by omega)]
  unfold Input.two
  by_cases zero : x.val.skip=0 <;>simp [zero]

theorem decoded (x : Given b) : eval x.val (value b.out)=x.val.value := by
  have small : x.val.skip<8 := Nat.mod_lt _ (by decide)
  have scaled : eval x.val shift=(Endian.bits x.val.skip).toUInt64 := by
    change 8*eval x.val offset=_
    rw [low];exact (UInt64.ofNat_mul 8 _).symm
  rw [chosen x,Input.value,value]
  by_cases crosses : x.val.two
  · have tail : 8-x.val.skip<8 := by have := crosses.1;omega
    have sub : 64-(Endian.bits x.val.skip).toUInt64=(Endian.bits (8-x.val.skip)).toUInt64 := by
      have le : Endian.bits x.val.skip≤64 := by unfold Endian.bits;omega
      rw [show Endian.bits (8-x.val.skip)=64-Endian.bits x.val.skip by unfold Endian.bits;omega]
      exact (UInt64.ofNat_sub le).symm
    simp only [crosses,decide_true,↓reduceIte]
    change (x.val.left <<< (eval x.val shift % 64)) ||| (x.val.right >>> ((64-eval x.val shift) % 64))=_
    rw [scaled,sub,Blend.small small,Blend.small tail];rfl
  · simp only [crosses,decide_false,Bool.false_eq_true,↓reduceIte]
    change x.val.left <<< (eval x.val shift % 64)=_
    rw [scaled,Blend.small small];rfl
end Vive.Core.Reference.Library.PackedKey.Span
