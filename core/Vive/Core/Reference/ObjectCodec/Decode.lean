-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Image

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s : ObjectShape} {data : ByteArray}

private theorem decode_from (h : Form src s base v) (seen : ∀ i b, src i b → data[i]! = b) :
    readObject s data base = some v := by
  induction h with
  | @scalar t v raw off value bytes =>
    rw [read_scalar]
    have actual : gather data off (ObjectShape.scalar t).layout.size = low raw (ObjectShape.scalar t).layout.size :=
      (word_eq _ _ _ (fun i hi => seen _ _ (bytes i hi))).trans (joined _ _ (size_le t))
    rw [actual, value.recovered]
  | fields many len _ ih =>
    rw [decode_parts many, unpacked.mpr ⟨len, ih⟩]
    rfl

theorem Stored.decoded (h : Stored data s base v) : readObject s data base = some v :=
  decode_from h (fun _ _ b => (fetch_iff.mp b).2)

/-- Successful decoding fixes the scalar leaves and their byte lanes.
    Establishing that every address is in storage also requires bounds. -/
theorem read_form {s : ObjectShape} (read : readObject s data base = some v) :
    Form (fun i b => data[i]! = b) s base v := by
  by_cases many : composite s
  · rw [decode_parts many,Option.map_eq_some'] at read
    obtain ⟨_,rows,rfl⟩ := read
    obtain ⟨len,each⟩ := unpacked.mp rows
    exact .fields many len fun _ _ _ hit => read_form (each _ _ _ hit)
  · cases s <;> try contradiction
    obtain ⟨_,value,lanes⟩ := read_carrier read
    exact .scalar value (fun i hi => (lanes i hi).symm)
termination_by sizeOf s
decreasing_by exact smaller (List.of_mem_zip hit).1

theorem read_form_iff : readObject s data base = some v ↔ Form (fun i b => data[i]! = b) s base v :=
  ⟨read_form,fun h => decode_from h (fun _ _ b => b)⟩

theorem representation {s : ObjectShape} (ok : aligned s) (fit : base + s.layout.size ≤ data.size) (read : readObject s data base = some v) :
    Stored data s base v := by
  apply (read_form read).move ok
  intro i hit b eq
  exact fetch_iff.mpr ⟨by have := hit.inside; omega,eq⟩

/-- Within an object of the declared extent, the reader succeeds
    exactly for the representation described by its scalar members. -/
theorem decode_iff (ok : aligned s) (fit : base + s.layout.size ≤ data.size) :
    readObject s data base = some v ↔ Stored data s base v := ⟨representation ok fit, Stored.decoded⟩

theorem refusal (ok : aligned s) (fit : base + s.layout.size ≤ data.size) :
    readObject s data base = none ↔ ¬∃ v, Stored data s base v := by
  simp only [← decode_iff ok fit]
  cases readObject s data base <;> simp

/-- The modeled read depends only on lookups at the scalar members. -/
theorem read_same {other : ByteArray} (shape : ordered s)
    (same : ∀ i, MemberByte i s 0 → data[base+i]! = other[offset+i]!) :
    readObject s data base = readObject s other offset := by
  apply Option.ext
  intro v
  simp only [Option.mem_def,read_form_iff]
  exact ⟨fun h => h.relocate shape fun i hit _ eq => (same i hit).symm.trans eq,
    fun h => h.relocate shape fun i hit _ eq => (same i hit).trans eq⟩

theorem decode_same {other : ByteArray} (ok : aligned s) (room : base + s.layout.size ≤ data.size)
    (fits : offset + s.layout.size ≤ other.size)
    (same : ∀ i, MemberByte i s 0 → data.data[base+i]? = other.data[offset+i]?) :
    readObject s data base = readObject s other offset := by
  apply read_same (aligned_ordered ok)
  intro i hit
  have bound := hit.inside.2
  have left : fetch data (base+i) data[base+i]! := fetch_iff.mpr ⟨by omega,rfl⟩
  have right : fetch other (offset+i) other[offset+i]! := fetch_iff.mpr ⟨by omega,rfl⟩
  exact Option.some.inj (left.symm.trans ((same i hit).trans right))

end Vive.Core.Reference.ObjectCodec
