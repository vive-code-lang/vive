-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Edit.Model
import Vive.Core.Reference.Library.PackedKey.Blend.Read
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.PackedKey.Edit
open Adapter
inductive Mark where | size | index | count | wire deriving DecidableEq
inductive Store where | original | leading | trailing deriving DecidableEq
abbrev F := Formula Mark
abbrev Part := Payload F Store
abbrev Slot := Symbol F Part
def i : F := .var .index
def size : F := .var .size
def n : F := .var .count
def wire : F := .var .wire
def slot := i >>> 3
def offset := i &&& 7
def room := 8-offset

def data (x : Request) : Env Mark Store where
  scalar
    | .size => x.k.size | .index => x.i | .count => x.count | .wire => x.wire
  object
    | .original => x.k.data.owner
    | .leading => x.leading.data.owner
    | .trailing => x.trailing.data.owner
  memory _ := x.mem
  policy := x.policy

def symbols (x : Request) := Formula.adapt (data x)
def values (x : Request) : Env Mark Part := {data x with object:=(symbols x).structured.object}
def eval (x : Request) (v : F) := v.eval (data x).scalar

theorem readSlot (x : Request) : eval x slot=x.slot.toUInt64 := Element.position x.toInput
theorem readOffset (x : Request) : eval x offset=x.skip.toUInt64 := by
  change x.i &&& 7=(x.i.toNat%8).toUInt64
  simpa using Extent.tailSize x.i.toNat x.i.toNat_lt
theorem readRoom (x : Request) : eval x room=(8-x.skip).toUInt64 := by
  change 8-eval x offset=_
  rw [readOffset];exact (UInt64.ofNat_sub (show x.skip≤8 by unfold Request.skip;omega)).symm

inductive Path where | declined | empty | one (short : Bool) | two deriving DecidableEq
def tree : Formula.Tree Mark Path :=
  let no := Diagram.leaf .declined
  let more := Diagram.branch ⟨.lt,n,room⟩ (.leaf (.one true)) (.branch ⟨.lt,room,n⟩ (.leaf .two) (.leaf (.one false)))
  .branch ⟨.le,i,size⟩ (.branch ⟨.le,n,size-i⟩ (.branch ⟨.le,n,8⟩ (.branch ⟨.eq,n,0⟩ (.leaf .empty) more) no) no) no
def path (x : Request) : Path :=
  if x.valid then
    if x.n=0 then .empty else
    if x.n<8-x.skip then .one true else if 8-x.skip<x.n then .two else .one false
  else .declined
abbrev Input := Formula.Input values tree
abbrev world (b : tree.Leaf) := Formula.world values tree b

private theorem planned (x : Request) : tree.eval (Formula.Test.run (values x).scalar)=path x := by
  change (if decide (x.i≤x.k.size) then if decide (x.count≤x.k.size-x.i) then if decide (x.count≤8) then
    if x.count==0 then Path.empty else if decide (x.count<eval x room) then .one true
    else if decide (eval x room<x.count) then .two else .one false
    else .declined else .declined else .declined)=_
  have fit : 8-x.skip < UInt64.size := by change 8-x.skip<2^64;omega
  simp only [decide_eq_true_eq,beq_iff_eq,readRoom,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,
    UInt64.toNat_ofNat_of_lt' fit,←UInt64.toNat_inj]
  unfold path Request.valid Request.n Request.start
  by_cases h : x.i.toNat≤x.k.size.toNat
  · rw [if_pos h,UInt64.toNat_sub_of_le _ _ h]
    have cap : (8:UInt64).toNat=8 := rfl
    have zero : (0:UInt64).toNat=0 := rfl
    rw [cap,zero]
    by_cases end_ : x.count.toNat≤x.k.size.toNat-x.i.toNat
    · rw [if_pos end_];by_cases small : x.count.toNat≤8
      · rw [if_pos small,if_pos (show x.i.toNat+x.count.toNat≤x.k.size.toNat ∧ x.count.toNat≤8 by omega)]
      · rw [if_neg small,if_neg (by omega)]
    · rw [if_neg end_,if_neg (by omega)]
  · rw [if_neg h,if_neg (by omega)]

theorem route (x : Input b) : b.out=path x.val := (Formula.chosen x).trans (planned x.val)
end Vive.Core.Reference.Library.PackedKey.Edit
