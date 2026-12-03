-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Image

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s : ObjectShape} {data : ByteArray}

theorem Stored.decoded (h : Stored data s base v) : readObject s data base = some v := by
  induction h with
  | @scalar t v raw off value bytes =>
    rw [read_scalar]
    have actual : gather data off (ObjectShape.scalar t).layout.size = low raw (ObjectShape.scalar t).layout.size :=
      (word_eq _ _ _ (fun i hi => (fetch_iff.mp (bytes i hi)).2)).trans (joined _ _ (size_le t))
    rw [actual, value.recovered]
  | fields many len _ ih =>
    rw [decode_parts many, unpacked.mpr ⟨len, ih⟩]
    rfl

private theorem read_byte {ty : Ty} (read : readObject (.scalar ty) data base = some v)
    (room : base + (ObjectShape.scalar ty).layout.size ≤ data.size) : Stored data (.scalar ty) base v := by
  rw [read_scalar] at read
  obtain ⟨raw, value, bits⟩ := canonical read
  refine .scalar value ?_
  intro i hi
  have small := size_le ty
  have b := unpack (fun k => data[base+k]!) (ObjectShape.scalar ty).layout.size small (i := i) (by omega)
  rw [if_pos hi] at b
  refine fetch_iff.mpr ⟨by omega, ?_⟩
  rw [← lane_low raw small hi, bits, lane_low _ small hi]
  exact b.symm

theorem representation {s : ObjectShape} (ok : aligned s) (fit : base + s.layout.size ≤ data.size) (read : readObject s data base = some v) :
    Stored data s base v := by
  by_cases many : composite s
  · rw [decode_parts many, Option.map_eq_some'] at read
    obtain ⟨_, rows, rfl⟩ := read
    obtain ⟨len, each⟩ := unpacked.mp rows
    refine .fields many len ?_
    intro child k v hit
    have included := (List.of_mem_zip hit).1
    have room := ((geometry ok).2.part included).2
    exact representation (aligned_part ok included) (by omega) (each _ _ _ hit)
  · cases s with
    | scalar => exact read_byte read fit
    | array | product => contradiction
termination_by sizeOf s
decreasing_by exact smaller (List.of_mem_zip hit).1

/-- Within an object of the declared extent, the reader succeeds
    exactly for the representation described by its scalar members. -/
theorem decode_iff (ok : aligned s) (fit : base + s.layout.size ≤ data.size) :
    readObject s data base = some v ↔ Stored data s base v := ⟨representation ok fit, Stored.decoded⟩

theorem refusal (ok : aligned s) (fit : base + s.layout.size ≤ data.size) :
    readObject s data base = none ↔ ¬∃ v, Stored data s base v := by
  simp only [← decode_iff ok fit]
  cases readObject s data base <;> simp

theorem decode_same {other : ByteArray} (ok : aligned s) (room : base + s.layout.size ≤ data.size)
    (fits : offset + s.layout.size ≤ other.size)
    (same : ∀ i, MemberByte i s 0 → data.data[base+i]? = other.data[offset+i]?) :
    readObject s data base = readObject s other offset := by
  have values (v : Value) : Stored data s base v ↔ Stored other s offset v := by
    constructor
    · exact fun h => h.move ok (fun i hit _ before => (same i hit).symm.trans before)
    · exact fun h => h.move ok (fun i hit _ after => (same i hit).trans after)
  cases read : readObject s data base with
  | some v => exact ((values v).mp (representation ok room read)).decoded.symm
  | none =>
    rw [refusal ok room] at read
    symm
    exact (refusal ok fits).mpr (by simpa only [← values] using read)

end Vive.Core.Reference.ObjectCodec
