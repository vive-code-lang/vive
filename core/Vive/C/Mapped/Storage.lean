-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges

/-!
# C application storage reached by a host record

An empty path denotes the object passed by pointer. Member paths are
relative to that object. The application supplies its C layout and
initialized fields. Object addresses, the pointer stored in a field,
and its pointee's stride are distinct quantities.
-/
namespace Vive.C.Mapped

structure Place where
  root : String
  path : List String := []
  deriving DecidableEq, Repr

def Place.object (name : String) : Place := ⟨name,[]⟩

/-- A snapshot while the application lends its records to a call. -/
structure Heap where
  address : Place → UInt64
  size : Place → UInt64
  integer : Place → Int
  pointer : Place → UInt64
  stride : Place → UInt64
  argument : String → UInt64

inductive Buffer where
  | parameter (ptr len : String)
  | counted (data count : Place)
  deriving DecidableEq, Repr

namespace Buffer

def base (h : Heap) : Buffer → UInt64
  | .parameter p _ => h.address (.object p)
  | .counted p _ => h.pointer p

def length (h : Heap) : Buffer → Int
  | .parameter _ n => (h.argument n).toNat
  | .counted _ n => h.integer n

def width (h : Heap) : Buffer → UInt64
  | .parameter p _ => h.size (.object p)
  | .counted d _ => h.stride d

/-- The C element type has positive size. An integer count field
fits its declared integer type of at most 64 bits. -/
def Sized (h : Heap) (b : Buffer) := 0 < (b.width h).toNat ∧ b.length h < (2^64 : Int)

def extent (h : Heap) (b : Buffer) := (b.length h).toNat * (b.width h).toNat
def Fits (h : Heap) (b : Buffer) := 0 ≤ b.length h ∧ b.extent h < 2^64

def castSize (v : Int) := (v % (2^64 : Int)).toNat.toUInt64
def sizeMax := UInt64.ofNat (2^64-1)

private def positiveOrZero (v : Int) := !(v != 0 && !(v > 0))

private def nonnegative (h : Heap) (b : Buffer) :=
  match b with
  | .parameter .. => true
  | .counted .. => positiveOrZero (b.length h)

/-- Tests as evaluated in the 64-bit size_t / uintmax_t C interface.
The count can have a signed or unsigned source type. -/
def passes (h : Heap) (b : Buffer) :=
  let n := b.length h
  b.nonnegative h && !(castSize n > sizeMax / b.width h)

def bytes (h : Heap) (b : Buffer) := castSize (b.length h) * b.width h

private theorem castSize_eq (lo : 0 ≤ v) (hi : v < 2^64) : (castSize v).toNat = v.toNat := by
  rw [castSize,UInt64.toNat_ofNat']
  omega

theorem capacity (layout : Sized h b) : b.passes h ↔ b.Fits h := by
  have sign : b.nonnegative h = true ↔
      0 ≤ b.length h := by
    cases b <;> simp [length,nonnegative,positiveOrZero] <;> omega
  unfold passes
  rw [Bool.and_eq_true,sign]
  unfold Fits
  by_cases nonneg : 0 ≤ b.length h
  · simp only [nonneg,true_and,Bool.not_eq_true',decide_eq_false_iff_not,UInt64.lt_iff_toNat_lt,
      UInt64.toNat_div,castSize_eq nonneg layout.2]
    have top : sizeMax.toNat = 2^64-1 := rfl
    simp only [gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.toNat_div,castSize_eq nonneg layout.2,top,Nat.not_lt]
    rw [Nat.le_div_iff_mul_le layout.1]
    unfold extent
    omega
  · simp [nonneg]

theorem exact_bytes (layout : Sized h b) (ok : b.Fits h) : (b.bytes h).toNat = b.extent h := by
  rw [bytes,UInt64.toNat_mul,castSize_eq ok.1 layout.2]
  exact Nat.mod_eq_of_lt ok.2

end Buffer

inductive Area where
  | object (place : Place)
  | buffer (data : Buffer)
  | bytes (ptr len : String)
  deriving DecidableEq, Repr

def Area.base (h : Heap) : Area → UInt64
  | .object p => h.address p
  | .buffer b => b.base h
  | .bytes p _ => h.address (.object p)

def Area.length (h : Heap) : Area → UInt64
  | .object p => h.size p
  | .buffer b => b.bytes h
  | .bytes _ n => h.argument n

def Area.extent (h : Heap) : Area → Nat
  | .object p => (h.size p).toNat
  | .buffer b => b.extent h
  | .bytes _ n => (h.argument n).toNat

end Vive.C.Mapped
