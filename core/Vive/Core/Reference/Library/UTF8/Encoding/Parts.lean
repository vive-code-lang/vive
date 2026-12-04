-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Encoding.Model
import Vive.Core.Reference.Library.Bytes.Lanes.Buffer

/-! The header and continuation markers occupy disjoint bits
    from the scalar’s base-64 digits in each output byte. -/
namespace Vive.Core.Reference.Library.UTF8.Encoding

open Bytes.Lanes (buffer)
def pos (w : Width) (i : Nat) := w.size-i-1
def digit (w : Width) (n i : Nat) := let q := n/64^(pos w i); if i=0 then q else q%64
def marker (w : Width) (i : Nat) := if i=0 then w.tag else 128
def payload (w : Width) (n : Nat) : Octets := fun i => (digit w n i).toUInt8
def tags (w : Width) : Octets := fun i => (marker w i).toUInt8
def mask : Width → UInt64
  | .one => 0
  | .two => 13871086852301127680
  | .three => 16177070599003176960
  | .four => 17329992653365837824
theorem mask_exact (w : Width) : mask w=buffer (tags w) w.size := by cases w <;> decide
theorem high (w : Width) (h : w.fits n) : digit w n 0 < (match w with | .one => 128 | .two => 32 | .three => 16 | .four => 8) := by
  cases w <;> simp [digit,pos,Width.fits,Width.size] at h ⊢ <;> omega
theorem payload_fit (w : Width) (h : w.fits n) (i : Nat) : digit w n i<256 := by
  by_cases z : i=0
  · rw [z]; have p := high w h; cases w <;> simp at p <;> omega
  · simp [digit,z]; omega
theorem compose (w : Width) (h : i<w.size) : raw w n i=marker w i + digit w n i := by
  unfold raw first marker digit pos; by_cases z : i=0 <;> simp [z,h]
private theorem joined (p m k : Nat) (lt : p<2^k) :
    (2^k*m+p).toUInt8=p.toUInt8 ||| (2^k*m).toUInt8 := by
  rw [Nat.two_pow_add_eq_or_of_lt lt,Nat.or_comm]
  exact UInt8.ofNat_or _ _
theorem separate (w : Width) (v : w.fits n) (h : i<w.size) :
    (raw w n i).toUInt8 = payload w n i ||| tags w i := by
  rw [compose w h]
  change (marker w i+digit w n i).toUInt8=(digit w n i).toUInt8 ||| (marker w i).toUInt8
  by_cases z : i=0
  · subst i
    have p := high w v
    cases w
    · simp [marker,Width.tag]
    · exact joined _ 6 5 p
    · exact joined _ 14 4 p
    · exact joined _ 30 3 p
  · rw [marker,if_neg z]
    have low : digit w n i<64 := by unfold digit; rw [if_neg z]; omega
    exact joined _ 2 6 low
theorem merged (w : Width) (v : w.fits n) :
    buffer (payload w n) w.size ||| mask w=buffer (fun i => (raw w n i).toUInt8) w.size := by
  rw [mask_exact]
  apply Bytes.Lanes.equal; intro i hi
  rw [Bytes.Lanes.bor,Bytes.Lanes.raw _ _ hi,Bytes.Lanes.raw _ _ hi,Bytes.Lanes.raw _ _ hi]
  by_cases h : 7-i<w.size
  · simp only [if_pos h,separate w v h]
  · simp [h]

end Vive.Core.Reference.Library.UTF8.Encoding
