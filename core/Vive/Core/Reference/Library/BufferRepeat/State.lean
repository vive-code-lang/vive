-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Code
import Vive.Core.Reference.Library.BufferRepeat.Growth

/-! The worker's public arguments and the initialized prefix held
    at its loop header. Three private words measure the next copy. -/
namespace Vive.Core.Reference.Library.BufferRepeat

def buffer (n : UInt64) (v : Value) (k : Nat) := Value.buffer n.toNat (Array.replicate k v)
def full (n : UInt64) (v : Value) := buffer n v n.toNat
def args (dst : Option Value) (n : UInt64) (v : Value) : Slots := #[dst,word n,some v]

structure Registers where
  size : Option Value := none
  room : Option Value := none
  stop : Option Value := none

def slots (dst : Option Value) (n : UInt64) (v : Value) (first : Option Value) (r : Registers) : Slots :=
  #[dst,word n,some v,first,r.size,r.room,r.stop]

def begin_ (dst : Option Value) (n : UInt64) (v : Value) := slots dst n v none {}
def active (n : UInt64) (v : Value) (k : Nat) (r : Registers) := slots (some (buffer n v k)) n v none r
def seeded (n : UInt64) (v : Value) := slots (some (buffer n v 0)) n v (some v) {}

theorem Worker.entry (h : Worker q wordCopy) : entrySlots q (args dst n v) = begin_ dst n v := by
  rw [entry_vacant_locals h.vacant]
  rfl

theorem local_args : Prefix (args dst n v) (slots dst n v first r) := rfl

def room (n : UInt64) (k : Nat) := n-k.toUInt64
def width (n : UInt64) (k : Nat) := if room n k < k.toUInt64 then room n k else k.toUInt64

theorem cast {n : UInt64} (le : k ≤ n.toNat) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le n.toNat_lt)

theorem room_eq {n : UInt64} (le : k ≤ n.toNat) : (room n k).toNat = n.toNat-k := by
  have prior : k.toUInt64 ≤ n := UInt64.le_iff_toNat_le.mpr (by rwa [cast le])
  rw [room,UInt64.toNat_sub_of_le _ _ prior,cast le]

theorem width_eq {n : UInt64} (le : k ≤ n.toNat) : (width n k).toNat = copied n.toNat k := by
  simp only [width,UInt64.lt_iff_toNat_lt,cast le,room_eq le,copied]
  split <;> first | rw [room_eq le]; omega | rw [cast le]; omega

def measured (k : Nat) (r : Registers) := {r with size := word k.toUInt64}
def ready (n : UInt64) (k : Nat) (r : Registers) := {measured k r with room := word (room n k)}
def prepared (n : UInt64) (k : Nat) := Registers.mk (word k.toUInt64) (word (room n k)) (word (width n k))

end Vive.Core.Reference.Library.BufferRepeat
