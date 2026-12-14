-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Sizes

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

inductive Phase where
  | refuse | head (short nonempty : Bool) | plan (extend : Bool) | setup (shifted : Bool)
  | each (shifted active : Bool) | tail (nonempty : Bool)
  deriving DecidableEq
abbrev Plan := Formula.Tree Mark Phase

private def prefix_ (b : Bool) : Plan :=
  .branch ⟨.eq,head b,0⟩ (.leaf (.head b false)) (.leaf (.head b true))
private def header : Plan :=
  .branch ⟨.lt,n,room⟩ (prefix_ true) (prefix_ false)
def validate : Plan :=
  let bad := Diagram.leaf .refuse
  let ok := Diagram.branch ⟨.le,at_,var .dst⟩ (.branch ⟨.le,n,var .dst-at_⟩ header bad) bad
  .branch ⟨.le,start,var .src⟩ (.branch ⟨.le,n,var .src-start⟩ ok bad) bad

def plan : Plan :=
  let no := Diagram.leaf (.plan false)
  let end_ := Diagram.branch ⟨.eq,var .limit,var .src⟩
    (.branch ⟨.eq,at_+n,var .dst⟩ (.leaf (.plan true)) no) no
  .branch ⟨.eq,residue,0⟩ no (.branch ⟨.eq,read &&& 7,0⟩ end_ no)
def setup : Plan :=
  let no := Diagram.leaf (.setup false)
  .branch ⟨.eq,amount,0⟩ no (.branch ⟨.eq,var .groups,0⟩ no (.leaf (.setup true)))
def each (b : Bool) : Plan :=
  .branch ⟨.lt,j,var .groups⟩ (.leaf (.each b true)) (.leaf (.each b false))
def tree : Plan :=
  let done := Diagram.branch ⟨.eq,var .tail,0⟩ (.leaf (.tail false)) (.leaf (.tail true))
  let loop := Diagram.branch ⟨.eq,var .shift_,1⟩ (each true) (each false)
  .branch ⟨.eq,var .stage,0⟩ validate (.branch ⟨.eq,var .stage,1⟩ plan
    (.branch ⟨.eq,var .stage,2⟩ setup (.branch ⟨.eq,var .stage,3⟩ loop done)))
abbrev Given := Formula.Input env tree
abbrev world (s : tree.Leaf) := Formula.world env tree s
def node (c : Cursor) : Sigma Given := ⟨Formula.choose tree env c,⟨c,rfl⟩⟩
def run (c : Cursor) (p : Plan) := p.eval (Formula.Test.run (env c).scalar)

def route (c : Cursor) : Phase := match c.stage with
  | .enter=>if c.x.valid then .head c.x.short (decide (0<c.x.head)) else .refuse
  | .plan=>.plan (decide c.x.extend)
  | .setup=>.setup (decide c.x.shifted)
  | .each=>.each (decide c.x.shifted) (decide (c.j<c.x.groups))
  | .finish=>.tail (decide (0<c.x.tail))

private theorem checkWindow (a n len : UInt64) (yes no : Phase) :
    (if decide (a≤len) then if decide (n≤len-a) then yes else no else no)=
      if a.toNat+n.toNat≤len.toNat then yes else no := by
  simp only [decide_eq_true_eq]
  by_cases fit : a≤len
  · rw [if_pos fit]
    have le := UInt64.le_iff_toNat_le.mp fit
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _ fit]
    split <;> split <;> first |rfl|omega
  · rw [if_neg fit,if_neg (by rw [UInt64.le_iff_toNat_le] at fit;omega)]

theorem zero (n : Nat) (small : n<2^64) : n.toUInt64=0 ↔ n=0 := by
  rw [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' small];rfl

private theorem start_ (c : Cursor) : run c header=.head c.x.short (decide (0<c.x.head)) := by
  have eq : run c header=run c (prefix_ c.x.short) := by
    change (if decide (c.x.count<eval c room) then run c (prefix_ true) else run c (prefix_ false))=_
    have sm : c.x.room<2^64 := by unfold Input.room;omega
    simp only [capacity,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' sm,Input.short,Input.n]
    by_cases h : c.x.count.toNat<c.x.room
    · rw [if_pos h,decide_eq_true h]
    · rw [if_neg h,decide_eq_false h]
  rw [eq]
  change (if eval c (head c.x.short)==0 then Phase.head _ false else .head _ true)=_
  have sm : c.x.head<2^64 := by have:=c.x.sizes.2.2;omega
  simp only [leading,beq_iff_eq,zero _ sm]
  by_cases z : c.x.head=0
  · simp [z]
  · simp [z,show 0<c.x.head by omega]

theorem enter (c : Cursor) : run c validate=
    if c.x.valid then .head c.x.short (decide (0<c.x.head)) else .refuse := by
  let x:=c.x
  change (if decide (x.start≤x.src.size) then if decide (x.count≤x.src.size-x.start) then
    if decide (x.index≤x.dest.size) then if decide (x.count≤x.dest.size-x.index) then run c header else Phase.refuse
    else .refuse else .refuse else .refuse)=_
  rw [checkWindow,checkWindow,start_]
  unfold Input.valid Input.srcEnd Input.dstEnd Input.from_ Input.at_ Input.n
  by_cases h : c.x.start.toNat+c.x.count.toNat≤c.x.src.size.toNat <;>simp [x,h]
end Vive.Core.Reference.Library.PackedKey.Copy
