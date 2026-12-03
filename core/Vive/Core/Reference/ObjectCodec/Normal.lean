-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Encode

namespace Vive.Core.Reference.ObjectCodec
variable {s : ObjectShape} {data : ByteArray}

/-- The unsigned carrier at the byte boundary. Interpretation of
    signed integers and floating bits belongs to the declared type. -/
def raw? : Value → Option UInt64
  | .word w => some w
  | .octet b => some b.toUInt64
  | .fp _ bits => some bits.toNat.toUInt64
  | _ => none

theorem Carrier.raw (c : Carrier v bits) : raw? v = some bits := by cases c <;> rfl

/-- Interpret the emitted low bits against the declared domains.
    The result depends on the shape and the supplied value. -/
def normalize : ObjectShape → Value → Option Value
  | .scalar t, v => (raw? v).bind fun word => decode t (low word (ObjectShape.scalar t).layout.size)
  | shape, .record xs =>
    if xs.length = (parts shape).length then
      let rows := ((parts shape).zip xs).attach.mapM fun x => normalize x.val.1.1 x.val.2
      rows.map Value.record
    else none
  | _,_ => none
termination_by shape _ => sizeOf shape
decreasing_by exact smaller (List.of_mem_zip x.property).1

private theorem normal_parts (many : composite s) (len : xs.length = (parts s).length) :
    normalize s (.record xs) = (((parts s).zip xs).mapM fun x => normalize x.1.1 x.2).map Value.record := by
  cases s with
  | scalar => contradiction
  | array | product =>
    rw [normalize, if_pos len] <;> try simp
    exact congrArg (Option.map Value.record) (attached _ (fun (x : (ObjectShape × Nat) × Value) => normalize x.1.1 x.2))

private theorem pairs (as : List α) (bs : List β) (len : bs.length = as.length)
    (f : α → Option γ) (g : α × β → Option γ) (strict : ∀ a b, (a,b) ∈ as.zip bs → f a = g (a,b)) :
    as.mapM f = (as.zip bs).mapM g := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => cases len
    | cons b bs =>
      have head := strict _ _ (.head _)
      have tail := ih bs (by simpa using len) (fun x y h => strict x y (.tail _ h))
      simp [List.mapM_cons, head, tail]

theorem Image.value (h : Image Pattern (fetch data) s base v) : readObject s data base = normalize s v := by
  induction h with
  | @scalar t v raw off logical bytes =>
    rw [read_scalar, normalize, logical.raw]
    have actual : gather data off (ObjectShape.scalar t).layout.size = low raw (ObjectShape.scalar t).layout.size :=
      (word_eq _ _ _ (fun i hi => (fetch_iff.mp (bytes i hi)).2)).trans (joined _ _ (size_le t))
    rw [actual]
    rfl
  | fields many len _ ih =>
    rw [decode_parts many, normal_parts many len]
    apply congrArg (Option.map Value.record)
    exact pairs _ _ len _ _ (fun (t, k) v hit => ih t k v hit)

/-- Even a structurally correct input whose integer lies outside a
    restricted domain has a precise write/read behavior. -/
theorem normalized (ok : aligned s) (form : Writable s v) (fit : base + s.layout.size ≤ data.size) :
    readObject s (writeObject s data base v) base = normalize s v :=
  (pattern_write ok form fit).image.value

theorem normalized_iff (ok : aligned s) (form : Writable s v) : normalize s v = some v ↔ Representable s v := by
  let data : ByteArray := ⟨Array.replicate s.layout.size 0⟩
  have fit : 0 + s.layout.size ≤ data.size := by simp [data, ByteArray.size]
  have fresh : 0 + s.layout.size ≤ (writeObject s data 0 v).size := by rw [Backing.object_extent]; exact fit
  rw [← normalized ok form fit]
  exact ⟨fun h => (representation ok fresh h).representable, fun good => write_read ok good fit⟩

end Vive.Core.Reference.ObjectCodec
