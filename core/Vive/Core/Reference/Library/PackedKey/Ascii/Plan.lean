-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Cursor

namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Adapter
inductive Phase where
  | enter (ok : Bool) | end_ | group | one (wide : Bool) | marked (wide clamp : Bool)
  deriving DecidableEq

def atCell (wide : Bool) : Formula.Tree Arg Phase :=
  .branch ⟨.eq,bits,0⟩ (.leaf (.one wide))
    (.branch ⟨.lt,hi,cand⟩ (.leaf (.marked wide true)) (.leaf (.marked wide false)))
def tree : Formula.Tree Arg Phase :=
  .branch ⟨.eq,.var .begin_,1⟩
    (.branch ⟨.le,lo,hi⟩ (.branch ⟨.le,hi,size⟩ (.leaf (.enter true)) (.leaf (.enter false))) (.leaf (.enter false)))
    (.branch ⟨.lt,i,end_⟩
      (.branch ⟨.le,4,end_-i⟩ (.branch ⟨.eq,bundle,0⟩ (.leaf .group) (atCell true)) (atCell false))
      (.leaf .end_))
abbrev Given := Formula.Input env tree
abbrev world (s : tree.Leaf) := Formula.world env tree s

def cell (c : Cursor) (wide : Bool) :=
  if c.x.bits c.i=0 then Phase.one wide else .marked wide (decide (c.x.hi<c.x.candidate c.i))
def route (c : Cursor) :=
  if c.begin_ then Phase.enter (decide c.x.valid)
  else if c.i<c.x.end_ then
    if c.i+4≤c.x.end_ then if c.x.bundle c.i=0 then .group else cell c true else cell c false
  else .end_

private theorem seen (c : Cursor) (lt : c.i<c.x.end_) (wide) :
    (atCell wide).eval (Formula.Test.run (env c).scalar)=cell c wide := by
  change (if c.x.bits c.i==0 then Phase.one wide else
    if decide (c.x.limit<eval c cand) then .marked wide true else .marked wide false)=_
  simp only [beq_iff_eq,cell]
  by_cases z : c.x.bits c.i=0
  · rw [if_pos z,if_pos z]
  · rw [if_neg z,if_neg z,position]
    simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (c.x.bounded lt z)]
    unfold Input.hi;split <;> simp_all

theorem pick (r : Given s) : s.out=route r.val := by
  let c := r.val
  have eq := Formula.chosen r
  change s.out=(if (if c.begin_ then 1 else 0 : UInt64)==1 then
    if decide (c.x.i≤c.x.limit) then if decide (c.x.limit≤c.x.k.size) then .enter true else .enter false else .enter false
    else if decide (c.i.toUInt64<c.x.end_.toUInt64) then if decide (4≤c.x.end_.toUInt64-c.i.toUInt64) then
      if c.x.bundle c.i==0 then .group else (atCell true).eval (Formula.Test.run (env c).scalar)
      else (atCell false).eval (Formula.Test.run (env c).scalar) else .end_) at eq
  change s.out=route c
  rw [eq,route]
  by_cases op : c.begin_
  · simp only [op,↓reduceIte,beq_self_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le,Input.valid,Input.lo,Input.hi]
    by_cases a : c.x.i.toNat≤c.x.limit.toNat <;>by_cases b : c.x.limit.toNat≤c.x.k.size.toNat <;>simp [a,b]
  · have le := (c.go (by cases h : c.begin_ <;>simp_all)).2
    have bound := c.x.small
    simp only [op,Bool.false_eq_true,↓reduceIte,beq_iff_eq,decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,←UInt64.ofNat_sub le,
      UInt64.toNat_ofNat_of_lt' (show c.i<2^64 by omega),UInt64.toNat_ofNat_of_lt' bound,
      UInt64.toNat_ofNat_of_lt' (show c.x.end_-c.i<2^64 by omega)]
    by_cases lt : c.i<c.x.end_
    · rw [seen _ lt true,seen _ lt false]
      have size_ : (4 : UInt64).toNat≤c.x.end_-c.i ↔ c.i+4≤c.x.end_ := by change 4≤_ ↔ _;omega
      simp only [size_,lt,↓reduceIte]
      rfl
    · simp [lt]
end Vive.Core.Reference.Library.PackedKey.Ascii
