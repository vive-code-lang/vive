-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Edit.Shape

namespace Vive.Core.Reference.Library.PackedKey.Edit
open Adapter
abbrev Frame := Template F Part

def lead (p : Path) (after_ : Bool) : Frame :=
  #[cell (if after_ then .leading else .original),reg slot,reg offset,reg p.amount,reg wire]
def shifted := wire <<< Formula.binary .mul room 8
def trail (after_ : Bool) : Frame :=
  #[cell (if after_ then .trailing else .leading),reg (slot+1),reg 0,reg (n-room),reg shifted]

def front (x : Input s) (h : s.out.active) : Blend.Input :=
  let g := x.val.front (ready x h).1 (ready x h).2
  ⟨x.val.k,x.val.slot,x.val.skip,x.val.first,x.val.wire,g.1,g.2.1,g.2.2,x.val.policy,x.val.mem⟩
def back (x : Input s) (h : s.out=.two) : Blend.Input :=
  let g := x.val.back (ready x (by rw [h];rfl)).1 (split x h)
  ⟨x.val.leading,x.val.slot+1,0,x.val.second,x.val.tail,g.1,g.2.1,by simpa using g.2.2.1,x.val.policy,x.val.mem⟩

private theorem number (x : Input s) (f : F) : (world s x).value (reg f)=word (eval x.val f) :=
  congrArg word (Formula.asNumber_eq (values x.val) f)

theorem leading (x : Input s) (h : s.out.active) (b : Bool) :
    (world s x).slots (lead s.out b)=(front x h).args (if b then (front x h).new else (front x h).key) := by
  simp only [lead,Env.slots,List.map_toArray,List.map_cons,List.map_nil,number,readSlot,readOffset,amount x h]
  cases b <;>rfl

private theorem nextSlot (x : Request) : eval x (slot+1)=(x.slot+1).toUInt64 := by
  change eval x slot+1=_
  rw [readSlot];exact (UInt64.ofNat_add ..).symm

private theorem end_ (x : Input s) (h : s.out=.two) : eval x.val room=x.val.first.toUInt64 := by
  have sz := amount x (show s.out.active by rw [h];rfl)
  rw [h] at sz;exact sz
private theorem remaining (x : Input s) (h : s.out=.two) : eval x.val (n-room)=x.val.second.toUInt64 := by
  change x.val.count-eval x.val room=_
  rw [end_ x h,show x.val.count=x.val.n.toUInt64 from UInt64.ofNat_toNat.symm]
  exact (UInt64.ofNat_sub (Nat.le_of_lt (split x h))).symm
private theorem rest (x : Input s) (h : s.out=.two) : eval x.val shifted=x.val.tail := by
  have lt := split x h
  have le := (ready x (show s.out.active by rw [h];rfl)).1.2
  change x.val.wire <<< ((eval x.val room*8)%64)=_
  rw [end_ x h,Query.stride,show 8*x.val.first=Endian.bits x.val.first from rfl,Blend.small (by omega)]
  rfl

theorem trailing (x : Input s) (h : s.out=.two) (b : Bool) :
    (world s x).slots (trail b)=(back x h).args (if b then (back x h).new else (back x h).key) := by
  simp only [trail,Env.slots,List.map_toArray,List.map_cons,List.map_nil,number,nextSlot,remaining x h,rest x h]
  cases b <;>rfl

end Vive.Core.Reference.Library.PackedKey.Edit
