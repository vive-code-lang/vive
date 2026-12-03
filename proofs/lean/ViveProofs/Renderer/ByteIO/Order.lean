-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FieldSlice

/-! The relation between a fixed-width unsigned integer and its
    physical representation as a sequence of octets. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

open FieldSlice (packLE)

def order (big : Bool) (bytes : List α) := if big then bytes.reverse else bytes

@[simp] theorem length_order (big : Bool) (bytes : List α) : (order big bytes).length = bytes.length := by
  cases big <;> simp [order]

@[simp] theorem order_order (big : Bool) (bytes : List α) : order big (order big bytes) = bytes := by
  cases big <;> simp [order]

def decode (big : Bool) (bytes : List UInt8) : Nat := packLE (order big bytes)

/-- Extract low-order bytes after the usual unsigned narrowing. -/
def digits (n value : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => (value / 256^i.val).toUInt8

def encode (big : Bool) (n value : Nat) : List UInt8 := order big (digits n value)

@[simp] theorem digits_length (n value : Nat) : (digits n value).length = n := by simp [digits]

@[simp] theorem encode_length (big : Bool) (n value : Nat) : (encode big n value).length = n := by simp [encode]

theorem digits_cons (n value : Nat) : digits (n+1) value = value.toUInt8 :: digits n (value / 256) := by
  simp [digits,List.ofFn_succ,Nat.div_div_eq_div_mul,Nat.pow_succ']

private theorem narrow (value : Nat) : value.toUInt8.toNat = value % 256 := UInt8.toNat_ofNat'

private theorem digits_pack (bytes : List UInt8) : digits bytes.length (packLE bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    have digit := b.toNat_lt
    rw [List.length_cons,packLE,digits_cons,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt digit,Nat.zero_add,ih]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [narrow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt digit]

private theorem pack_digits (n value : Nat) : packLE (digits n value) = value % 256^n := by
  induction n generalizing value with
  | zero => simp [digits,packLE,Nat.mod_one]
  | succ n ih =>
    rw [digits_cons,packLE,narrow,ih,Nat.pow_succ']
    have hd : 256 ∣ 256 * 256^n := Nat.dvd_mul_right _ _
    simpa only [Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self] using
      Nat.mod_add_div (value % (256 * 256^n)) 256

theorem decode_bound (big : Bool) (bytes : List UInt8) : decode big bytes < 256^bytes.length := by
  simpa [decode] using FieldSlice.pack_lt (order big bytes)

@[simp] theorem decode_encode (big : Bool) (n value : Nat) : decode big (encode big n value) = value % 256^n := by
  simp [decode,encode,pack_digits]

@[simp] theorem encode_decode (big : Bool) (bytes : List UInt8) : encode big bytes.length (decode big bytes) = bytes := by
  have d := digits_pack (order big bytes)
  rw [length_order] at d
  simp [encode,decode,d]

theorem encode_mod (big : Bool) (n value : Nat) : encode big n (value % 256^n) = encode big n value := by
  simpa [decode_encode] using encode_decode big (encode big n value)

/-- Fixed-width reversal of all byte positions in an unsigned integer. -/
def swap (n value : Nat) : Nat := decode false (encode true n value)

theorem swap_decode (big : Bool) (bytes : List UInt8) : swap bytes.length (decode big bytes) = decode (!big) bytes := by
  have d := digits_pack (order big bytes)
  rw [length_order] at d
  unfold swap decode encode
  simp only [d]
  cases big <;> simp [order]

theorem encode_swap (big : Bool) (n value : Nat) : encode big n (swap n value) = encode (!big) n value := by
  unfold swap
  have d := digits_pack (order true (digits n value))
  simp only [length_order,digits_length] at d
  change order big (digits n (packLE (order true (digits n value)))) = order (!big) (digits n value)
  rw [d]
  cases big <;> simp [order]

theorem encode_lane (big : Bool) (n value i : Nat) (inside : i < (encode big n value).length) :
    (encode big n value)[i] = (value / 256^(if big then n-1-i else i)).toUInt8 := by
  cases big <;> simp [encode,order,digits,List.getElem_reverse]

theorem region (view : Reference.ByteView) (mem : Reference.Memory) (i : Nat) (l : ByteLayout) :
    decode l.bigEndian
      (List.ofFn fun k : Fin l.bytes => mem.regions[view.region]![view.start + i + k.val]!) =
        (view.wordAt mem i l).toNat := by
  rw [←FieldSlice.pack_wordAt]
  unfold decode FieldSlice.regionOctets
  congr 1
  cases h : l.bigEndian
  · rfl
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [order,List.getElem_reverse]

end ViveProofs.Renderer.ByteIO
