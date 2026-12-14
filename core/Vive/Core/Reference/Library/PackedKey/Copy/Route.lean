-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Paths

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

private theorem planning (c : Cursor) (ok : c.x.valid) : run c plan=.plan (decide c.x.extend) := by
  change (if eval c residue==0 then Phase.plan false else if (eval c read &&& 7)==0 then
    if c.x.srcEnd.toUInt64==c.x.src.size then
      if eval c (at_+n)==c.x.dest.size then .plan true else .plan false else .plan false else .plan false)=_
  obtain ⟨rd,_,src,dst⟩:=c.x.limits ok
  rw [partial_,from_,Extent.tailSize _ rd,dstEnd]
  have r : c.x.residue<2^64 := by unfold Input.residue;omega
  simp only [beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' r,
    UInt64.toNat_ofNat_of_lt' (show c.x.read%8<2^64 by omega),
    UInt64.toNat_ofNat_of_lt' src,UInt64.toNat_ofNat_of_lt' dst,Input.extend]
  by_cases nz : c.x.residue=0
  · simp [nz]
  by_cases aligned : c.x.read%8=0
  · by_cases atEnd : c.x.srcEnd=c.x.src.size.toNat <;>by_cases atDst : c.x.dstEnd=c.x.dest.size.toNat <;>simp [nz,aligned,atEnd,atDst]
  · simp [nz,aligned]

private theorem init (c : Cursor) (ok : c.x.valid) : run c setup=.setup (decide c.x.shifted) := by
  change (if eval c amount==0 then Phase.setup false else if c.x.groups.toUInt64==0 then .setup false else .setup true)=_
  have sm : Endian.bits c.x.amount<2^64 := by have:=c.x.width;unfold Endian.bits;omega
  rw [shifted c ok]
  simp only [beq_iff_eq]
  simp only [zero (Endian.bits c.x.amount) sm,zero c.x.groups c.x.small,Input.shifted]
  unfold Endian.bits
  by_cases z : c.x.amount=0
  · simp [z]
  by_cases q : c.x.groups=0
  · simp [q]
  · simp [q,z,show 8*c.x.amount≠0 by omega,show 0<c.x.groups by omega]

private theorem iteration (c : Cursor) (b) : run c (each b)=.each b (decide (c.j<c.x.groups)) := by
  change (if decide (c.j.toUInt64<c.x.groups.toUInt64) then Phase.each b true else .each b false)=_
  simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' c.x.small,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt c.bound c.x.small)]
  by_cases lt : c.j<c.x.groups
  · rw [if_pos lt,decide_eq_true lt]
  · rw [if_neg lt,decide_eq_false lt]

theorem pick (r : Given k) : k.out=route r.val := by
  let c:=r.val
  have eq:=Formula.chosen r
  change k.out=(if c.stage.mark==0 then run c validate else if c.stage.mark==1 then run c plan
    else if c.stage.mark==2 then run c setup else if c.stage.mark==3 then
      if (if c.x.shifted then 1 else 0 : UInt64)==1 then run c (each true) else run c (each false)
    else if c.x.tail.toUInt64==0 then .tail false else .tail true) at eq
  change k.out=route c
  rw [eq,route]
  cases h : c.stage with
  | enter=>exact enter c
  | plan=>exact planning c (c.valid (by simp [h]))
  | setup=>exact init c (c.valid (by simp [h]))
  | each=>
    change (if (if c.x.shifted then 1 else 0 : UInt64)==1 then run c (each true) else run c (each false))=_
    by_cases q : c.x.shifted <;>simp [q,iteration]
  | finish=>
    change (if c.x.tail.toUInt64==0 then Phase.tail false else .tail true)=_
    have sm : c.x.tail<2^64 := by unfold Input.tail Input.residue;split<;>omega
    simp only [beq_iff_eq,zero _ sm]
    by_cases z : c.x.tail=0
    · simp [z]
    · simp [z,show 0<c.x.tail by omega]
end Vive.Core.Reference.Library.PackedKey.Copy
