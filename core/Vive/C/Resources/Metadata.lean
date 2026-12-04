-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Order

/-! Copy an eight-byte word to or from an address that may be unaligned.
Both integer byte orders use the existing Reference codec. -/
namespace Vive.C.Resources.Metadata

open Vive.Core.Reference.Library
abbrev Order := Endian.Format
abbrev Bytes := Endian.Octets

def read (s : Order) (bytes : Bytes) (start : Nat) :=
  (Endian.decode s (fun i => bytes (start+i)) 8).toUInt64

def write (s : Order) (bytes : Bytes) (start : Nat) (word : UInt64) : Bytes := fun p =>
  if start ≤ p ∧ p < start+8 then Endian.encode s word.toNat 8 (p-start) else bytes p

theorem lane (j : Nat) (inside : j < 8) :
    write s bytes p w (p+j) = Endian.encode s w.toNat 8 j := by simp [write,inside,Nat.add_sub_cancel_left]

theorem outside (apart : j < p ∨ p+8 ≤ j) : write s bytes p w j = bytes j := by
  unfold write
  rw [if_neg (by omega)]

theorem equal {a b : Bytes} (same : ∀ j < 8, a (p+j) = b (q+j)) : read s a p = read s b q := by
  unfold read
  rw [Endian.congr_decode s same]

theorem recovers {bytes : Bytes} {n : UInt64} (stored : ∀ j < 8, bytes (p+j) = Endian.encode s n.toNat 8 j) :
    read s bytes p = n := by
  have bound : n.toNat < Endian.radix 8 := UInt64.toNat_lt n
  unfold read
  rw [Endian.congr_decode s stored,Endian.decode_encode s bound]
  exact UInt64.ofNat_toNat

theorem saved (s : Order) (m : Bytes) (start : Nat) (word : UInt64) :
    read s (write s m start word) start = word := recovers (fun j h => lane j h)

end Vive.C.Resources.Metadata
