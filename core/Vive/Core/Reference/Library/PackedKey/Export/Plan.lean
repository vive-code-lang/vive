-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Cursor
import Vive.Core.Reference.Library.PackedKey.Blend.Model

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter Bytes.Lanes

def base (s : Phase) := if s=.full then Formula.binary .mul i 8 else Formula.binary .mul 8 groups
def add (q : F) (k : Nat) := if k=0 then q else q+.lit k.toUInt64
def up (q : F) (k : Nat) := if k=0 then q else q <<< .lit (Endian.bits k).toUInt64

/-- A final packet consumes four, two and one bytes in descending order. -/
def position (s : Phase) (m : Nat) := add (add (base s) (min m 4)) (m-4)
def cursor (m : Nat) := up (up packet (min m 4)) (m-4)
def encode (m : Nat) (l : ByteLayout) :=
  if l.bytes=8 then cursor m else cursor m >>> .lit (Endian.bits (8-l.bytes)).toUInt64

private theorem aligned (r : Given s) (nz : 0<width s) : eval r.val (base s)=(8*r.val.i).toUInt64 := by
  cases s with
  | enter=>contradiction
  | full=>exact Query.stride _
  | tail t=>
    change 8*eval r.val groups=_
    rw [count,←(last r).2.1]
    exact (UInt64.ofNat_mul 8 _).symm

private theorem plus (c : Cursor) (p : F) (k : Nat) : eval c (add p k)=eval c p+k.toUInt64 := by
  unfold add
  by_cases h : k=0
  · simp [h]
  · rw [if_neg h];simp only [eval,Formula.eval_add,Formula.eval_lit];rfl

theorem index (r : Given s) (m : Nat) (nz : 0<width s) :
    eval r.val (position s m)=(8*r.val.i+m).toUInt64 := by
  rw [position,plus,plus,aligned r nz,UInt64.add_assoc,
    show (min m 4).toUInt64+(m-4).toUInt64=(min m 4+(m-4)).toUInt64 from (UInt64.ofNat_add ..).symm,
    show min m 4+(m-4)=m by omega]
  exact (UInt64.ofNat_add ..).symm

private theorem move (c : Cursor) (p : F) (lt : k+j<8) :
    bytes (eval c (up p k)) j=bytes (eval c p) (k+j) := by
  by_cases h : k=0
  · simp [up,h]
  · have shift_ : eval c (up p k)=forward (eval c p) k := by
      rw [up,if_neg h]
      unfold eval
      simp only [Formula.eval_shl,Formula.eval_lit]
      change _ <<< ((Endian.bits k).toUInt64%64)=_
      rw [Blend.small (by omega)];rfl
    rw [shift_];exact Bytes.Lanes.next _ lt

theorem byte (c : Cursor) (lt : m+j<8) :
    bytes (eval c (cursor m)) j=c.x.k.octet (8*c.i+m+j) := by
  rw [cursor,move _ _ (show m-4+j<8 by omega),move _ _ (show min m 4+(m-4+j)<8 by omega),
    show min m 4+(m-4+j)=m+j by omega,Nat.add_assoc]
  exact c.x.cell lt

theorem result (c : Cursor) (m : Nat) (l : ByteLayout) : eval c (encode m l)=field (eval c (cursor m)) l := by
  unfold encode field
  by_cases h : l.bytes=8
  · simp [h,Endian.bits]
  · have le : 0<l.bytes := by cases l <;>decide
    rw [if_neg h]
    unfold eval
    simp only [Formula.eval_shr,Formula.eval_lit]
    change _ >>> ((Endian.bits (8-l.bytes)).toUInt64%64)=_
    rw [Blend.small (by omega)]
end Vive.Core.Reference.Library.PackedKey.Export
