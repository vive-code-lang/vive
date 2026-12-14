-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Decode

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {kind : Kind} {data : ByteArray} {s : ObjectShape}

/-- The exact initialized bytes and the frame condition for all
    positions outside scalar members, including interior padding. -/
structure Update (kind : Kind) (s : ObjectShape) (pos : Nat) (value : Value) (before after : ByteArray) : Prop where
  image : Image kind (fetch after) s pos value
  frame : ∀ i, ¬ MemberByte i s pos → after.data[i]? = before.data[i]?

private def Writes (kind : Kind) (s : ObjectShape) (v : Value) :=
  ∀ (data : ByteArray) pos, pos + s.layout.size ≤ data.size → Update kind s pos v data (writeObject s data pos v)

private def Carries (kind : Kind) := ∀ t v w, kind t v w → Carrier v w

private theorem single (logical : kind t v w) (carried : Carrier v w) : Writes kind (.scalar t) v := by
  intro data base room
  rw [write_scalar t data base carried]
  constructor
  · refine .scalar logical ?_
    intro i hi
    exact fetch_iff.mpr ⟨by rw [spread_size]; omega, spread_lane room hi⟩
  · exact fun pos apart => spread_outside w data (fun ⟨lo,hi⟩ => apart (.scalar lo hi))

private theorem stage (ps : List (ObjectShape × Nat)) (xs : List Value) (len : xs.length = ps.length)
    (order : Ordered lo hi ps) (room : base + hi ≤ data.size)
    (each : ∀ t p v, ((t,p),v) ∈ ps.zip xs → ordered t ∧ Writes kind t v) :
    let result := encodeParts data base ps xs
    (∀ t p v, ((t,p),v) ∈ ps.zip xs → Image kind (fetch result) t (base+p) v) ∧
      (∀ i, (∀ t p, (t,p) ∈ ps → ¬ MemberByte i t (base+p)) → result.data[i]? = data.data[i]?) := by
  induction ps generalizing xs lo data with
  | nil => simp [encodeParts]
  | cons row ps ih =>
    cases xs with
    | nil => cases len
    | cons v vs =>
      obtain ⟨s, off⟩ := row
      let one := writeObject s data (base+off) v
      have enough := order.2.bound
      obtain ⟨shape, handler⟩ := each s off v (.head _)
      have head := handler data (base+off) (by omega)
      have more : base + hi ≤ one.size := by rw [show one.size = data.size from Backing.object_extent ..]; exact room
      obtain ⟨fields, stable⟩ := ih vs (by simpa using len) order.2 more (fun _ _ _ hit => each _ _ _ (.tail _ hit))
      have remained : Image kind (fetch (encodeParts one base ps vs)) s (base+off) v := by
        apply head.image.relocate shape
        intro i contains _ seen
        refine (stable (base+off+i) ?_).trans seen
        intro t p inTail touched
        have upper := contains.inside
        have bottom := (order.2.part inTail).1
        have lower := touched.inside
        omega
      refine ⟨?_, ?_⟩
      · intro t p x hit
        rcases List.mem_cons.mp hit with eq | inTail
        · cases eq; exact remained
        · exact fields _ _ _ inTail
      · intro i no
        exact (stable i (fun _ _ h => no _ _ (.tail _ h))).trans (head.frame i (no _ _ (.head _)))

private theorem writes (form : Image kind source s off v) (legal : Carries kind) (shape : ordered s) : Writes kind s v := by
  induction form with
  | scalar value _ => exact single value (legal _ _ _ value)
  | fields many len _ ih =>
    intro data base room
    rw [encode_parts many len]
    obtain ⟨ready, stable⟩ := stage _ _ len (ordered_parts shape) room (fun t p x hit => by
      have good := ordered_part shape (List.of_mem_zip hit).1
      exact ⟨good, ih t p x hit good⟩)
    exact ⟨.fields many len ready, fun i miss => stable i (fun _ _ hit inside => miss (member_of_ordered shape hit inside))⟩

theorem ordered_write (shape : ordered s) (value : Representable s v) (fit : base + s.layout.size ≤ data.size) :
    Update Scalar s base v data (writeObject s data base v) :=
  writes value (fun _ _ _ h => h.carrier) shape data base fit

theorem write (shape : aligned s) (value : Representable s v) (fit : base + s.layout.size ≤ data.size) :
    Update Scalar s base v data (writeObject s data base v) :=
  ordered_write (aligned_ordered shape) value fit

theorem pattern_write (shape : aligned s) (value : Writable s v) (fit : base + s.layout.size ≤ data.size) :
    Update Pattern s base v data (writeObject s data base v) :=
  writes value (fun _ _ _ h => h) (aligned_ordered shape) data base fit

/-- Writing the exact currently stored value preserves the whole
    backing array, including bytes that have no logical member. -/
theorem Image.rewrite (form : Image Pattern (fetch data) s off v) : writeObject s data off v = data := by
  induction form with
  | scalar carry lanes =>
    rw [write_scalar _ _ _ carry]
    exact spread_same lanes
  | fields many len _ ih =>
    rw [encode_parts many len]
    unfold encodeParts
    apply List.foldlRecOn (motive := fun x => x = data)
    · rfl
    · rintro bytes eq ⟨⟨t,p⟩,x⟩ hit
      subst bytes
      exact ih t p x hit

theorem read_write (shape : aligned s) (fit : base + s.layout.size ≤ data.size) (read : readObject s data base = some v) :
    writeObject s data base v = data :=
  (representation shape fit read).raw.rewrite

theorem write_read (shape : aligned s) (value : Representable s v) (fit : base + s.layout.size ≤ data.size) :
    readObject s (writeObject s data base v) base = some v :=
  Stored.decoded (write shape value fit).image

end Vive.Core.Reference.ObjectCodec
