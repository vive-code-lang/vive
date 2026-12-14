-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Padding

/-! A shifted load combines only the two adjacent words it needs.
    Bytes past the requested range remain unspecified until masking. -/
namespace Vive.Core.Reference.Library.PackedKey.Span
open Bytes.Lanes

def merge (left right : UInt64) (skip : Nat) :=
  forward left skip ||| (right >>> (Endian.bits (8-skip)).toUInt64)

theorem extracts (a b : UInt64) (nz : 0<skip) (small : skip<8) (lt : j<8) :
    bytes (merge a b skip) j = if skip+j<8 then bytes a (skip+j) else bytes b (skip+j-8) := by
  change lane (merge a b skip) (7-j)=_
  rw [merge,bor,up _ (by omega) small,right _ (by omega)]
  by_cases h : skip+j<8
  · rw [if_pos (by omega),outside b (by omega),if_pos h,show 7-j-skip=7-(skip+j) by omega]
    simp [bytes,stream]
  · rw [if_neg (by omega),if_neg h,show 7-j+(8-skip)=7-(skip+j-8) by omega]
    simp [bytes,stream]

def trim (w : UInt64) (n : Nat) :=
  if n<8 then forward (w >>> (Endian.bits (8-n)).toUInt64) (8-n) else w
theorem clipped (w : UInt64) (nz : 0<n) (lt : j<8) :
    bytes (trim w n) j = if j<n then bytes w j else 0 := by
  unfold trim
  by_cases small : n<8
  · rw [if_pos small]
    change lane (forward ..) (7-j)=_
    rw [up _ (by omega) (by omega)]
    by_cases keep : j<n
    · rw [if_pos (by omega),if_pos keep,right _ (by omega),show 7-j-(8-n)+(8-n)=7-j by omega]
      rfl
    · rw [if_neg (by omega),if_neg keep]
  · rw [if_neg small,if_pos (by omega)]

def read (k : Key) (i n : Nat) :=
  let skip := i%8
  let slot := i/8
  let left := k.data.cells[slot]!
  if skip≠0 ∧ 8-skip<n then merge left k.data.cells[slot+1]! skip else forward left skip

theorem atByte (k : Key) (lt : j<8) (want : j<n) : bytes (read k i n) j=k.octet (i+j) := by
  let skip := i%8
  let slot := i/8
  let left := k.data.cells[slot]!
  let right := k.data.cells[slot+1]!
  have small : skip<8 := Nat.mod_lt _ (by decide)
  have pos : i=8*slot+skip := by unfold slot skip;omega
  have eq : bytes (read k i n) j=if skip+j<8 then bytes left (skip+j) else bytes right (skip+j-8) := by
    change bytes (if skip≠0 ∧ 8-skip<n then merge left right skip else forward left skip) j=_
    by_cases two : skip≠0 ∧ 8-skip<n
    · rw [if_pos two];exact extracts _ _ (Nat.pos_of_ne_zero two.1) small lt
    · have full : skip+j<8 := by omega
      rw [if_neg two,if_pos full];exact next _ full
  rw [eq];unfold Key.octet
  by_cases first : skip+j<8
  · rw [if_pos first,show (i+j)/8=slot by omega,show (i+j)%8=skip+j by omega]
  · rw [if_neg first,show (i+j)/8=slot+1 by omega,show (i+j)%8=skip+j-8 by omega]

structure Input extends Element.Input where
  count : UInt64
  nonempty : 0<count.toNat
  fits : i.toNat+count.toNat≤k.size.toNat

namespace Input
variable (x : Input)
def slot := x.i.toNat/8
def skip := x.i.toNat%8
def two := x.skip≠0 ∧ 8-x.skip<x.count.toNat
instance : Decidable x.two := inferInstanceAs (Decidable (_≠_ ∧ _<_))
def left := x.k.data.cells[x.slot]!
def right := x.k.data.cells[x.slot+1]!
def value := if x.two then merge x.left x.right x.skip else forward x.left x.skip
def contents (j : Nat) := x.k.octet (x.i.toNat+j)

theorem one : x.slot<x.k.data.cells.size := by
  have := x.nonempty;have := x.fits;rw [x.sized];unfold slot extent;omega
theorem second (h : x.two) : x.slot+1<x.k.data.cells.size := by
  have := x.fits;rw [x.sized];unfold two skip at h;unfold slot extent;omega
theorem byte (lt : j<8) (want : j<x.count.toNat) : bytes x.value j=x.contents j :=
  atByte x.k (i:=x.i.toNat) lt want

theorem block : trim x.value x.count.toNat=buffer x.contents (min 8 x.count.toNat) := by
  apply equal;intro j lt
  have q := clipped x.value x.nonempty (show 7-j<8 by omega)
  change lane _ (7-(7-j))=_ at q
  rw [show 7-(7-j)=j by omega] at q
  rw [q,raw _ _ lt]
  by_cases ok : 7-j<x.count.toNat
  · rw [if_pos ok,if_pos (by omega)];exact x.byte (by omega) ok
  · rw [if_neg ok,if_neg (by omega)]
end Input
end Vive.Core.Reference.Library.PackedKey.Span
