-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Packet

namespace Vive.Core.Reference.Library.PackedKey
open Bytes.Lanes

def Key.octet (x : Key) (i : Nat) := bytes (x.data.cells[i/8]!) (i%8)
theorem Query.decode (r : Query) (id : Nat) (lt : i<r.len) : (r.key id).octet i=r.data i := by
  have h : i/8<extent r.len := by unfold extent;omega
  have eq : (r.key id).data.cells[i/8]?=some (r.packet (i/8)) := by
    simp [key,r.get h]
  unfold Key.octet
  rw [getElem!_def,eq];exact r.byte i lt

namespace Element
structure Input where
  k : Key
  sized : k.sized
  i : UInt64
  policy : RunPolicy
  mem : Memory

def valid (x : Input) := x.i.toNat<x.k.size.toNat
instance (x : Input) : Decidable (valid x) := inferInstanceAs (Decidable (_<_))
def index (x : Input) := x.i.toNat/8
def lane (x : Input) := 7-x.i.toNat%8
def value (x : Input) := (x.k.octet x.i.toNat).toUInt64
def args (x : Input) (v : Option Value) := #[some (ContentKey.view x.k),word x.i,v]
def spec (x : Input) : Adapter.Call :=
  ⟨args x none,x.mem,x.policy,0,decide (valid x),args x (if valid x then word (value x) else none),x.mem⟩

theorem fits (h : valid x) : index x<x.k.data.cells.size := by
  rw [x.sized];unfold index extent;unfold valid at h;omega

private theorem mask (x : UInt64) : x &&& 255=x.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,UInt8.toNat_toUInt64,UInt64.toNat_toUInt8]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

theorem position (x : Input) : (x.i >>> 3)=(index x).toUInt64 := by
  have h := Extent.groups x.i.toNat x.i.toNat_lt
  rw [show x.i.toNat.toUInt64=x.i from UInt64.ofNat_toNat] at h;exact h

theorem amount (x : Input) : (7 - (x.i &&& 7))*8 = (8*lane x).toUInt64 := by
  have h := Extent.tailSize x.i.toNat x.i.toNat_lt
  rw [show x.i.toNat.toUInt64=x.i from UInt64.ofNat_toNat] at h
  have sub : (lane x).toUInt64=7-(x.i.toNat%8).toUInt64 := UInt64.ofNat_sub (show x.i.toNat%8≤7 by omega)
  rw [h,←sub,Query.stride]

theorem extract (x : Input) :
    IR.Bin.shr.eval x.k.data.cells[index x]! (8*lane x).toUInt64 &&& 255=value x := by
  have h : lane x<8 := by unfold lane;omega
  have small : (8*lane x).toUInt64 < 64 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_ofNat_of_lt' (show 8*lane x<2^64 by omega)]
    change 8*lane x<64;omega)
  change _=(Bytes.Lanes.lane _ (lane x)).toUInt64
  rw [asShift _ h,mask]
  simp only [IR.Bin.eval,UInt64.mod_eq_of_lt small]
  rfl

end Element
end Vive.Core.Reference.Library.PackedKey
