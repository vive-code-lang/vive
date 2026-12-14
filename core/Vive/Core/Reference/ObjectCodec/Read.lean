-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Words

namespace Vive.Core.Reference

/-- Raw object windows share the byte region. Readers decode a fresh value
    and check every restricted field before publishing it. -/
def readObject (shape : ObjectShape) (data : ByteArray) (atByte : Nat) : Option Value := do
  match shape with
  | .scalar ty =>
    ObjectCodec.decode ty (ObjectCodec.gather data atByte shape.layout.size)
  | .array n e =>
    let stride := e.layout.size
    return .record (← (List.range n).mapM fun i => readObject e data (atByte+i*stride))
  | .product _ fields =>
    return .record (← (fields.attach.zip shape.layout.offsets).mapM fun (f,off) => readObject f.val data (atByte+off))
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

namespace ObjectCodec

theorem membersDecode (xs : List α) (f : α → Option Value) :
    (xs.mapM f).isSome = xs.all (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.all_cons,← ih]
    cases f x <;> cases xs.mapM f <;> rfl

private theorem collected (xs : List α) (f : α → Option Value) :
    ((do return Value.record (← xs.mapM f)) : Option Value).isSome = xs.all (fun x => (f x).isSome) := by
  rw [←membersDecode]
  cases xs.mapM f <;> rfl

/-- Padding does not participate in decoding. Every unrestricted leaf
    accepts every bit pattern. -/
theorem plain_decodes {s : ObjectShape} (plain : s.plain) : (readObject s data off).isSome := by
  cases s with
  | scalar t =>
    rw [ObjectShape.plain] at plain
    rw [readObject]; exact plain_scalar plain _
  | array n e =>
    rw [ObjectShape.plain] at plain
    rw [readObject,collected,List.all_eq_true]
    exact fun _ _ => plain_decodes plain
  | product a fs =>
    rw [ObjectShape.plain,List.all_eq_true] at plain
    rw [readObject,collected,List.all_eq_true]
    rintro ⟨f,k⟩ hit
    exact plain_decodes (plain f (List.of_mem_zip hit).1)
termination_by sizeOf s
decreasing_by
  · subst_vars; simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    subst_vars; simp; omega

/-- Projection needs the enclosing value's validity. An array of
    unrestricted elements needs no inspection at any length. -/
private def valid (s : ObjectShape) (data : ByteArray) (off : Nat) : Bool :=
  match s with
  | .scalar .boolean => decide (data[off]!.toUInt64 ≤ 1)
  | .scalar (.integer d) => d.storage.contains (d.storage.rep.decode (gather data off s.layout.size))
  | .scalar _ => s.bytePlain
  | .array n e =>
    if e.plain then true else
      let stride := e.layout.size
      (List.range n).all fun i => valid e data (off+i*stride)
  | .product _ fs =>
    (fs.attach.zip s.layout.offsets).all fun (f,k) => valid f.val data (off+k)
termination_by sizeOf s
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

private theorem valid_eq (s : ObjectShape) (data : ByteArray) (off : Nat) :
    valid s data off = (readObject s data off).isSome := by
  rw [valid.eq_def]
  split
  · rw [readObject,ObjectShape.layout]
    simp [gather,word,place,Nat.fold_succ,decode,guard]
    by_cases h : data[off]!.toUInt64 ≤ 1 <;> simp [h,failure]
  · rw [readObject]
    simp [decode, Ty.intDomain?, guard]
    split <;> simp_all [failure]
  · rename_i t _ _
    by_cases plain : (ObjectShape.scalar t).bytePlain
    · rw [plain,readObject]; exact (plain_scalar plain _).symm
    cases t <;> simp_all [ObjectShape.bytePlain,readObject,decode,Ty.intDomain?]
  · split
    · exact (plain_decodes (by rw [ObjectShape.plain]; assumption)).symm
    dsimp only
    rw [readObject,collected]
    congr 1; funext i
    exact valid_eq _ _ _
  · rw [readObject,collected]
    congr 1; funext pair
    obtain ⟨f,k⟩ := pair
    exact valid_eq _ _ _
termination_by sizeOf s
decreasing_by
  · subst_vars; simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    subst_vars; simp; omega

@[simp] abbrev invalid (s : ObjectShape) (data : ByteArray) (off : Nat) := (readObject s data off).isNone
@[inline] private def rejected (s : ObjectShape) (data : ByteArray) (off : Nat) := !valid s data off

@[csimp] private theorem invalid_eq_rejected : invalid = rejected := by
  funext s data off
  rw [invalid,rejected,valid_eq]
  cases readObject s data off <;> rfl

end ObjectCodec

end Vive.Core.Reference
