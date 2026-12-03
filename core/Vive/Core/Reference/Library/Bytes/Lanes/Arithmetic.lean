-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Model

/-! If every octet sum fits, word addition acts independently
    in each lane. The dual condition for subtraction excludes
    borrows and yields the corresponding difference. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

open Endian (Octets pack tail)
def NoCarry (f g : Octets) (n : Nat) := ∀ i<n, (f i).toNat+(g i).toNat<256
def NoBorrow (x y : UInt64) := ∀ i<8, (lane y i).toNat ≤ (lane x i).toNat
def sum (f g : Octets) : Octets := fun i => f i+g i
def sub (f g : Octets) : Octets := fun i => f i-g i

theorem pack_sum (h : NoCarry f g n) : pack (sum f g) n=pack f n+pack g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have rest := ih (f := tail f) (g := tail g) (fun i hi => h (i+1) (by omega))
    have lo := h 0 (by omega)
    change (f 0+g 0).toNat+256*pack (sum (tail f) (tail g)) n =
      (f 0).toNat+256*pack (tail f) n+((g 0).toNat+256*pack (tail g) n)
    rw [UInt8.toNat_add,rest]; omega

theorem add (h : NoCarry (lane x) (lane y) 8) (lt : i<8) : lane (x+y) i = lane x i+lane y i := by
  have eq : assembled (sum (lane x) (lane y)) = x+y := by
    unfold assembled
    rw [pack_sum h,original,original]; simp
  rw [←eq,read _ lt]; rfl

theorem subtract (h : NoBorrow x y) (lt : i<8) : lane (x-y) i=lane x i-lane y i := by
  let z := assembled (sub (lane x) (lane y))
  have value (i : Nat) (lt : i<8) : lane z i = lane x i-lane y i := read _ lt
  have fits : NoCarry (lane z) (lane y) 8 := by
    intro i lt
    have a := (lane x i).toNat_lt
    have b := h i lt
    rw [value i lt,UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr b)]; omega
  have eq : z+y=x := equal _ _ (fun j hj => by rw [add fits hj,value j hj,UInt8.sub_add_cancel])
  have word_ : x-y=z := by rw [←eq,UInt64.add_sub_cancel]
  rw [word_,value i lt]

end Vive.Core.Reference.Library.Bytes.Lanes
