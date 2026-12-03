-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII
import Vive.Core.Reference.Library.UTF8.Pairs
import Vive.Core.Reference.Library.UTF8.Mask.Program
import Vive.Core.Reference.Library.UTF8.Model

/-! The inner window retains its original packed input and
    counts complete bytes in a shifted copy. Each move consumes
    a positive certified prefix or identifies the faulty scalar. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
open Bytes.Lanes (bytes forward)

structure Packet where
  bits : UInt64
  room : UInt64
  mem : Memory
  policy : RunPolicy
abbrev Packet.n (p : Packet) := p.room.toNat
def Packet.limit (p : Packet) := UTF8.limit p.n
def Packet.result (p : Packet) := chunk (bytes p.bits) p.n
def args (p : Packet) := #[word p.bits,word p.room,none,none]
def output (p : Packet) (v : Verdict) := #[word p.bits,word p.room,word v.used.toUInt64,err v]
def spec (p : Packet) : Call := ⟨args p,p.mem,p.policy,0,validated p.result,output p p.result,p.mem⟩

structure Current where
  p : Packet
  w : UInt64
  used : Nat
  le : used ≤ p.limit
  saved : Slots

def Current.first (p : Packet) (saved : Slots) : Current := ⟨p,p.bits,0,Nat.zero_le _,saved⟩
def Current.left (x : Current) := x.p.limit - x.used
def Current.f (x : Current) := bytes x.w
def Current.result (x : Current) := bounded x.p.n (advance x.used (scan x.f x.left))
theorem initial (p : Packet) (slots) : (Current.first p slots).result=p.result := by
  simp [Current.first,Current.result,Current.left,Current.f,Packet.result,Packet.limit,chunk]

theorem Packet.le (p : Packet) : p.limit ≤ 8 := Nat.min_le_right ..
theorem Current.length (x : Current) : x.left ≤ 8 := Nat.le_trans (Nat.sub_le ..) x.p.le
theorem Current.sum (x : Current) : x.used+x.left=x.p.limit := Nat.add_sub_of_le x.le
def Current.more (x : Current) := x.p.limit < x.p.n
instance (x : Current) : Decidable x.more := inferInstanceAs (Decidable (_ < _))

def Current.next (x : Current) (k : Nat) (le : k≤x.left) (saved : Slots) : Current :=
  ⟨x.p,forward x.w k,x.used+k,by have := x.sum; omega,saved⟩
theorem Current.agrees (x : Current) (le : k≤x.left) (saved) :
    Agree (x.next k le saved).f (UTF8.next x.f k) (x.left-k) :=
  fun _ lt => Bytes.Lanes.next x.w (by have := x.length; omega)

theorem Current.advanced (x : Current) (le : k ≤ x.left) (ok : Clean x.f k) (saved) :
    (x.next k le saved).result=x.result := by
  have rem : (x.next k le saved).left=x.left-k := (Nat.sub_sub ..).symm
  have scan_ := (x.agrees le saved).scan
  unfold result
  rw [rem,scan_,ok.resume le,advance_more]; rfl

theorem Current.atEnd (x : Current) (clean : Clean x.f x.left) : x.result = valid (x.used+x.left) := by
  rw [result,clean.valid,show advance x.used (valid x.left)=valid (x.used+x.left) from rfl,bounded_ok]

theorem Current.faulty (x : Current) (nz : 0<x.left) (h : probe x.f x.left = some k) :
    x.result = if k=0 ∧ x.more then valid x.used else ⟨x.used,some k⟩ := by
  rw [result,failed h nz]
  simp only [bounded,advance,failure,Nat.add_zero,Option.some.injEq,more,Packet.limit,and_comm]

end Vive.Core.Reference.Library.UTF8.Window
