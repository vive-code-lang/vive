-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Parts
import Vive.Core.Reference.ObjectCodec.Scalar

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)

abbrev Kind := Ty → Value → UInt64 → Prop
abbrev Source := Nat → UInt8 → Prop

/-- A scalar has a specified word and little-endian bytes.
    An aggregate has exactly one value for each declared field or
    element, interpreted recursively at its computed offset. -/
inductive Image (kind : Kind) (src : Source) : ObjectShape → Nat → Value → Prop where
  | scalar (logical : kind t v raw) (bytes : ∀ i < (ObjectShape.scalar t).layout.size, src (off+i) (lane raw i)) :
      Image kind src (.scalar t) off v
  | fields (many : composite s) (len : xs.length = (parts s).length)
      (each : ∀ child k v, ((child,k),v) ∈ (parts s).zip xs → Image kind src child (off+k) v) :
      Image kind src s off (.record xs)

abbrev Form := Image Scalar
abbrev Pattern : Kind := fun _ => Carrier
abbrev Writable (s : ObjectShape) (v : Value) := Image Pattern (fun _ _ => True) s 0 v

/-- Representability ignores placement and the contents of any storage. -/
abbrev Representable (s : ObjectShape) (v : Value) := Form (fun _ _ => True) s 0 v

def fetch (data : ByteArray) (i : Nat) (b : UInt8) := data.data[i]? = some b

/-- The scalar members reside at their declared offsets in this
    storage. The positions of padding bytes carry no value. -/
abbrev Stored (data : ByteArray) := Form (fetch data)

variable {s : ObjectShape} {i : Nat} {data : ByteArray}

theorem fetch_iff : fetch data i b ↔ i < data.size ∧ data[i]! = b := by
  rw [fetch, byte, Array.getElem?_eq_some_iff]
  by_cases ok : i < data.data.size
  · simp [ByteArray.size, ok, getElem!_pos data.data i ok]
  · simp [ByteArray.size, ok]

theorem Image.forget (form : Image kind src s pos v) (at_ : Nat) : Image kind (fun _ _ => True) s at_ v := by
  induction form generalizing at_ with
  | scalar value _ => exact .scalar value (fun _ _ => True.intro)
  | fields many len _ ih => exact .fields many len (fun child k v hit => ih child k v hit _)

theorem Image.weaken {other : Kind} (form : Image kind src s pos v)
    (logical : ∀ t v raw, kind t v raw → other t v raw) : Image other src s pos v := by
  induction form with
  | scalar value at_ => exact .scalar (logical _ _ _ value) at_
  | fields many len _ ih => exact .fields many len ih

theorem Image.raw (form : Form src s pos v) : Image Pattern src s pos v := form.weaken (fun _ _ _ h => h.carrier)

/-- A represented value consists of scalar carriers and records. -/
theorem Image.values {P : Value → Prop} (image : Image Pattern src s base v)
    (leaf : ∀ {x bits}, Carrier x bits → P x)
    (record : ∀ xs, (∀ x ∈ xs, P x) → P (.record xs)) : P v := by
  induction image with
  | scalar item _ => exact leaf item
  | @fields s xs off many len each ih =>
    apply record xs
    intro x hit
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hit
    have pair := List.getElem_mem (l := (parts s).zip xs) (n := i) (by simp [←len,hi])
    rw [List.getElem_zip] at pair
    exact ih _ _ _ pair

theorem Form.representable (form : Form src s pos v) : Representable s v := form.forget 0

/-- The exact scalar member bytes determine the representation,
    independently of the base address and any surrounding padding. -/
theorem Image.relocate {src dst : Source} (form : Image kind src s start v) (shape : ordered s)
    (copy : ∀ i, MemberByte i s 0 → ∀ b, src (start+i) b → dst (next+i) b) :
    Image kind dst s next v := by
  induction form generalizing next with
  | scalar value bytes => exact .scalar value (fun i hi => copy i (.scalar (by omega) (by omega)) _ (bytes i hi))
  | fields many len _ ih =>
    refine .fields many len ?_
    intro child k v has
    have included := (List.of_mem_zip has).1
    apply ih child k v has (ordered_part shape included)
    intro i at_ b h
    have selected := member_of_ordered shape included (off := 0) (pos := k+i) (by simpa using shiftMember at_ k)
    simp only [Nat.add_assoc] at h ⊢
    exact copy (k+i) selected _ h

theorem Image.move {src dst : Source} (form : Image kind src s start v) (shape : aligned s)
    (copy : ∀ i, MemberByte i s 0 → ∀ b, src (start+i) b → dst (next+i) b) :
    Image kind dst s next v :=
  form.relocate (aligned_ordered shape) copy

theorem Image.preserved {next : ByteArray} (old : Image kind (fetch data) s base v) (ok : aligned s)
    (same : ∀ i, MemberByte i s base → next.data[i]? = data.data[i]?) : Image kind (fetch next) s base v := by
  apply old.move ok
  intro i hit b h
  exact (same _ (by simpa using shiftMember hit base)).trans h

end Vive.Core.Reference.ObjectCodec
