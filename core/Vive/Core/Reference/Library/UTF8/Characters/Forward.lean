-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Fields

/-! The decoder retains 5, 10 or 15 bits before each continuation.
    Moving each mask back through earlier appends leaves the lead
    bits specified by the scalar width. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input evaluate index)
open Collection.Stages
variable {r : Input} {a : Letter}
structure Present (r : Input) (a : Letter) : Prop where
  valid : a.valid (data r)
  within : a.end_≤total r
  bound : total r<2^64
abbrev stream (r : Input) (a : Letter) := next (data r) a.base
theorem Present.at_ (h : Present r a) (lt : j<a.width) : a.base+j<total r := by
  have v := h.within; unfold Letter.end_ at v; omega
theorem Present.byte (h : Present r a) (eq : index r pos=a.base+j) (lt : j<a.width) :
    Continues r (Plan.read pos) (fun w => evaluate r w=(stream r a j).toUInt64) :=
  supplied_byte eq (h.at_ lt)
theorem Present.value (h : Present r a) :
    (Payload.forward (stream r a) (a.width-1)).toNat = a.code := by
  rw [h.valid.width,Payload.decoded h.valid.scalar,h.valid.point]

namespace Payload
-- The low six bits carry the new continuation and survive the mask.
private theorem keep (x : UInt64) (b : UInt8) (mask : UInt64) (hm : 63 &&& mask = 63) :
    append x b &&& mask = append (x &&& (mask >>> 6)) b := by
  apply UInt64.eq_of_toBitVec_eq
  let a := x.toBitVec
  let c := b.toUInt64.toBitVec
  let m := mask.toBitVec
  change ((a <<< 6) ||| (c &&& 63)) &&& m = ((a &&& (m >>> 6)) <<< 6) ||| (c &&& 63)
  have h : 63#64 &&& m = 63#64 := congrArg UInt64.toBitVec hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have low := congrArg (fun v : BitVec 64 => v[i]) h
  simp only [BitVec.getElem_and] at low
  by_cases small : i < 6
  · simp [hi,small,Bool.and_assoc,low]
  · simp [hi,small,Bool.and_or_distrib_right,Bool.and_assoc,low,show 6+(i-6)=i by omega]
private def staged (f : Octets) : Nat → UInt64
  | 0 => (f 0).toUInt64
  | j+1 => append (staged f j &&& Plan.mask j) (f (j+1))

private theorem assembled (f : Octets) : staged f (size f-1)=forward f (size f-1) := by
  unfold size width head
  by_cases a : (f 0).toNat<128
  · simp [staged,a,first]
  by_cases b : (f 0).toNat<224
  · simp [a,b,staged,Plan.mask,joined,first,digit]
  by_cases c : (f 0).toNat<240
  · simp only [a,b,c,↓reduceIte,Nat.reduceSub,staged,Plan.mask,joined,empty,first]
    rw [keep _ _ 1023 (by decide), UInt64.and_assoc]
    rfl
  simp only [a,b,c,↓reduceIte,Nat.reduceSub,staged,Plan.mask,joined,empty,first]
  rw [keep _ _ 32767 (by decide), UInt64.and_assoc,
    show (1023:UInt64) &&& ((32767:UInt64) >>> 6) = 511 by decide,
    keep _ _ 511 (by decide), UInt64.and_assoc]
  rfl
end Payload

private theorem count (b : UInt8) (h : evaluate r w=b.toUInt64) :
    Continues r (Plan.tails w) (fun n => n=width b.toNat-1) := by
  have val : index r w=b.toNat := by rw [index,h,UInt8.toNat_toUInt64]
  refine ⟨width b.toNat-1,?_,rfl⟩
  simp only [Plan.tails,Adapter.Diagram.eval,Collection.Laws.lt,Collection.Laws.le,val,decide_eq_true_eq]
  change (if b.toNat<128 then _ else if 128≤b.toNat then
    (if 224≤b.toNat then (if 240≤b.toNat then _ else _) else (if 240≤b.toNat then _ else _)) else _)=_
  simp only [width,ready,Adapter.Diagram.eval,←Nat.not_lt]
  by_cases a : b.toNat<128 <;> by_cases c : b.toNat<224 <;> by_cases d : b.toNat<240 <;>
    simp [a,c,d] <;> omega

private theorem extend (b : UInt8) (h : evaluate r y=b.toUInt64) :
    evaluate r (Plan.append (Plan.band x k) y)=Payload.append (evaluate r x &&& k) b := by
  simp only [Plan.append,combine,shift,band,h]; rfl

private theorem loop (h : Present r a) (n : Nat) (eq : j+1+n=a.width)
    (read : index r pos=a.base+(j+1)) (val : evaluate r x=Payload.staged (stream r a) j) :
    Continues r (Plan.forward n j pos x) (decoded r a.end_ a.code) := by
  induction n generalizing j pos x with
  | zero =>
    have end_ : index r pos=a.end_ := by unfold Letter.end_; omega
    have size_ : size (stream r a)=a.width := h.valid.width.symm
    have value : index r x=a.code := by
      rw [index,val,show j=size (stream r a)-1 by omega,Payload.assembled,size_,h.value]
    exact accept end_ value h.valid.unicode
  | succ n ih =>
    have le : j+1<a.width := by omega
    apply Continues.then_ (h.byte read le)
    intro v b
    apply ih (j:=j+1) (by omega)
    · rw [offset read (h.at_ le) h.bound]; omega
    · rw [extend _ b,val,Payload.staged]

theorem forward (h : Present r a) (pos : index r Plan.front=a.base) :
    Continues r Plan.first (decoded r a.end_ a.code) := by
  have width := h.valid.size
  have eq : index r Plan.front=a.base+0 := pos
  apply Continues.then_ (h.byte eq width.1)
  intro byte b
  apply Continues.then_ (count _ b)
  intro n packet
  have number : n=a.width-1 := by rw [packet,h.valid.width]; rfl
  apply loop h _ (j:=0) (by omega)
  · exact offset eq (h.at_ width.1) h.bound
  · exact b

end Vive.Core.Reference.Library.UTF8.Characters
