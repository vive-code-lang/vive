-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Owners.Allocation
import Vive.Compiler.Optimization.OwnerDefaults.Allocation

/-! A parsed assignment of zero to a uint64_t and a parsed memset of
    complete words produce the same 8-bit bytes in either order. The
    allocator's extent proves that offsets and lengths fit size_t. -/
namespace ViveProofs.Renderer.Owners
open Vive.C.Owners.Allocation Vive.Compiler.Optimization.OwnerDefaults

def WellSized (maxSize words : Nat) := 8 * words ≤ maxSize

theorem converted_index (alloc : WellSized maxSize words) (inside : i < words) :
    i % (maxSize+1) = i := Nat.mod_eq_of_lt (by unfold WellSized at alloc; omega)

private theorem representable (i : Offset) (maxSize : Nat) (h : i.number ≤ maxSize) :
    i.eval maxSize = i.number := by
  cases i
  · rfl
  · exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

def startByte (maxSize : Nat) : Store → Nat
  | .word i | .memset i _ => 8 * i.eval maxSize

def byteCount (maxSize : Nat) : Store → Nat
  | .word _ => 8
  | .memset _ n => (n.eval maxSize * 8) % (maxSize+1)

def extent (maxSize : Nat) (s : Store) := (startByte maxSize s, startByte maxSize s + byteCount maxSize s)

def Inside (words : Nat) (s : Store) := s.range.1 < s.range.2 ∧ s.range.2 ≤ words

theorem extent_eq {s : Store} (bounds : Inside words s) (size : WellSized maxSize words) :
    extent maxSize s = (8 * s.range.1,8 * s.range.2) := by
  unfold WellSized at size
  cases s with
  | word i =>
    simp only [Inside,Store.range] at bounds
    simp only [extent,startByte,byteCount,Store.range,representable i maxSize (by omega)]
    congr 1
  | memset lo n =>
    simp only [Inside,Store.range] at bounds
    have bytes : n.number * 8 < maxSize+1 := by omega
    simp only [extent,startByte,byteCount,Store.range,representable lo maxSize (by omega),
      representable n maxSize (by omega),Nat.mod_eq_of_lt bytes]
    congr 1
    omega

theorem bounded {s : Store} (bounds : Inside words s) (size : WellSized maxSize words) :
    0 < byteCount maxSize s ∧ startByte maxSize s + byteCount maxSize s ≤ 8 * words ∧
      startByte maxSize s + byteCount maxSize s ≤ maxSize := by
  have h := extent_eq bounds size
  simp only [extent,Prod.mk.injEq] at h
  unfold Inside at bounds
  unfold WellSized at size
  omega

abbrev Bytes := Nat → Option UInt8

def byte (big : Bool) (lane : Nat) (w : UInt64) : UInt8 :=
  (w.toNat / 2 ^ (8 * (if big then 7-lane else lane))).toUInt8

def encode (big : Bool) (data : Array UInt64) : Bytes := fun i =>
  data[i/8]?.map (byte big (i%8))

def write (maxSize : Nat) (data : Bytes) (s : Store) : Bytes := fun byte =>
  if Includes (extent maxSize s) byte then some 0 else data byte

def writes (maxSize : Nat) (data : Bytes) (stores : List Store) :=
  stores.foldl (write maxSize) data

theorem same_bytes {data : Array UInt64} (ok : Inside data.size s) (fits : WellSized maxSize data.size) :
    write maxSize (encode big data) s = encode big (zeroRange data s.range) := by
  funext i
  have eq : Includes (extent maxSize s) i ↔ Includes s.range (i / 8) := by
    simp only [extent_eq ok fits,Includes]
    omega
  simp only [write,eq,encode,zeroRange,Array.getElem?_mapIdx]
  by_cases hit : Includes s.range (i/8)
  · have live : i/8 < data.size := Nat.lt_of_lt_of_le hit.2 ok.2
    simp [hit,live,byte]
  · simp [hit]

theorem contents {data : Array UInt64} (ok : ∀ s ∈ stores, Inside data.size s) (fits : WellSized maxSize data.size) :
    writes maxSize (encode big data) stores = encode big (zeroRanges data (stores.map Store.range)) := by
  induction stores generalizing data with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp ok
    change writes maxSize (write maxSize (encode big data) s) ss = encode big (zeroRanges (zeroRange data s.range) _)
    rw [same_bytes h fits]
    apply ih <;> simpa only [zeroRange,Array.size_mapIdx] using (by assumption)

end ViveProofs.Renderer.Owners
