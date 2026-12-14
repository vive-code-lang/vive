-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Element.Model
import Vive.Core.Reference.Library.Bytes.Lanes.Bits
import Vive.BitCount.Scan

namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Bytes.Lanes

private theorem highest (x : Nat) (nz : x≠0) :
    x.testBit x.log2 ∧ ∀ b,x.log2<b → x.testBit b=false := by
  have above (b : Nat) (h : x.log2<b) : x.testBit b=false :=
    Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp h)
  refine ⟨?_,above⟩
  cases eq : x.testBit x.log2
  · have hi : x<2^x.log2 := Nat.lt_pow_two_of_testBit x (by
      intro b le
      by_cases same : b=x.log2
      · rwa [same]
      · exact above _ (by omega))
    have := (Nat.log2_lt nz).mpr hi
    omega
  · rfl

def where_ (w : UInt64) := (Vive.BitEnd.high.count w).toNat/8

theorem firstByte (w : UInt64) (nz : w≠0) :
    where_ w<8 ∧ bytes w (where_ w)≠0 ∧ ∀ j<where_ w,bytes w j=0 := by
  have pos : w.toNat≠0 := by intro no;apply nz;exact UInt64.toNat_inj.mp no
  let k := w.toNat.log2
  obtain ⟨yes,no⟩ := highest _ pos
  have size : (Vive.BitEnd.high.count w).toNat+k+1=64 := by
    rw [Vive.BitCount.correct];exact Vive.BitCount.leading_pos pos w.toNat_lt
  have whereEq : where_ w=7-k/8 := by unfold where_;omega
  rw [whereEq]
  refine ⟨by omega,?_,?_⟩
  · intro zero
    have high := lane_bit w (show k/8<8 by omega) (show k%8<8 by omega)
    change lane w (7-(7-k/8))=0 at zero
    rw [show 7-(7-k/8)=k/8 by omega] at zero
    rw [zero,show 8*(k/8)+k%8=k by omega] at high
    change bit 0 _ = w.toNat.testBit k at high
    rw [yes] at high
    simp [bit] at high
  · intro j lt
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro b in_
    change bit (lane w (7-j)) b=bit 0 b
    rw [lane_bit _ (by omega) in_]
    change w.toNat.testBit _=_
    rw [no _ (by omega)];simp [bit]

def high := (0x8080808080808080 : UInt64)
def mask (skip : Nat) := high >>> (Endian.bits skip).toUInt64
def marks (w : UInt64) (skip : Nat) := w &&& mask skip

theorem flagMatch (w : UInt64) (lt : j<8) (small : k<8) :
    mark (bytes (marks w k) j) ↔ k≤j ∧ 128≤(bytes w j).toNat := by
  change flag (w &&& (Bytes.Lanes.high >>> (Endian.bits k).toUInt64)) (7-j) ↔ _
  rw [flag_and,rightFlag _ small]
  by_cases before : j<k
  · rw [tooHigh Bytes.Lanes.high (show 8≤7-j+k by omega)];simp [show ¬k≤j by omega]
  · rw [highSet (by omega),Bool.and_true]
    change mark (bytes w j) ↔ _
    simp [mark_eq,show k≤j by omega]

private theorem flagged (v : UInt8) (nz : v &&& 128 ≠ 0) : mark (v &&& 128) := by
  cases bit_ : mark (v &&& 128)
  · exfalso
    apply nz
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq;intro b
    by_cases h : b=7
    · subst b;exact bit_
    · rw [UInt8.toNat_and,Nat.testBit_and,
        show (128 : UInt8).toNat=2^7 by decide,Nat.testBit_two_pow_of_ne (Ne.symm h)]
      simp
  · rfl

theorem hit (w : UInt64) (lt : k<8) (h : marks w k≠0) :
    let j := where_ (marks w k)
    j<8 ∧ k≤j ∧ 128≤(bytes w j).toNat ∧ ∀ i,k≤i → i<j → (bytes w i).toNat<128 := by
  obtain ⟨small,nz,no⟩ := firstByte _ h
  let j := where_ (marks w k)
  have lane_ : bytes (marks w k) j=bytes w j &&& lane Bytes.Lanes.high (7-j+k) := by
    change lane (w &&& (Bytes.Lanes.high >>> (Endian.bits k).toUInt64)) (7-j)=_
    rw [band,right _ lt];rfl
  have active : 7-j+k<8 := by
    by_cases yes : 7-j+k<8
    · exact yes
    · rw [lane_,outside _ (by omega)] at nz
      simp at nz
  rw [highAt active] at lane_
  have one : mark (bytes (marks w k) j) := by rw [lane_] at nz ⊢;exact flagged _ nz
  obtain ⟨ge,hi⟩ := (flagMatch w small lt).mp one
  refine ⟨small,ge,hi,fun i lo by_=>?_⟩
  have empty := no i by_
  by_cases hi : 128≤(bytes w i).toNat
  · have mark_ := (flagMatch w (by omega) lt).mpr ⟨lo,hi⟩
    rw [empty] at mark_;contradiction
  · omega

end Vive.Core.Reference.Library.PackedKey.Ascii
