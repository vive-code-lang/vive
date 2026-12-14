-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.LayoutPath
import Vive.Core.Reference.ObjectCodec.Schema
import Vive.Core.IR.Object.Proof

namespace Vive.Core.Reference.ObjectCodec
open ObjectShape (ofType describes)

private theorem collected (f : α → Result β) (xs : List α) (ys : List β) :
    xs.mapM f = .ok ys ↔ ys.length = xs.length ∧ ∀ x y, (x,y) ∈ xs.zip ys → f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure, Except.pure]
  | cons x xs ih =>
    constructor
    · intro ran
      rw [List.mapM_cons] at ran
      obtain ⟨y, head, run⟩ := Result.bind_ok ran
      obtain ⟨ys, tail, done⟩ := Result.bind_ok run
      cases done
      obtain ⟨len, rows⟩ := (ih ys).mp tail
      refine ⟨by simp [len], ?_⟩
      intro a b hit
      rcases List.mem_cons.mp hit with eq | next
      · cases eq; exact head
      · exact rows a b next
    · rintro ⟨len, rows⟩
      cases ys with
      | nil => cases len
      | cons y ys =>
        have head := rows x y (.head _)
        have tail := (ih ys).mpr ⟨by simpa using len, fun a b has => rows a b (.tail _ has)⟩
        simp [List.mapM_cons, head, tail, pure, Except.pure, bind, Except.bind]

theorem array_of (made : ofType rs t = .ok item) : ofType rs (.array n t) = .ok (.array n item) := by
  rw [ofType.eq_def]
  simp [Ty.isScalar, made, bind, Except.bind, pure, Except.pure]

private theorem field_pair {rows : List Field} {shapes : List ObjectShape}
    (hit : (field, child) ∈ rows.zip shapes) :
    ∃ f : {x // x ∈ shapes}, f.val = child ∧ (f, field.ty) ∈ shapes.attach.zip (rows.map Field.ty) := by
  obtain ⟨i, h, item⟩ := paired.mp hit
  obtain ⟨idx, val⟩ := List.getElem?_eq_some_iff.mp item
  have bound : i < shapes.attach.length := by simpa using idx
  exact ⟨shapes.attach[i], by simpa using val, paired.mpr ⟨i, getElem?_pos shapes.attach i bound, by simp [h]⟩⟩

private theorem atom {u t : Ty} (spec : describes rs (.scalar u) t) : ofType rs t = .ok (.scalar u) := by
  rw [describes] at spec
  obtain ⟨eq, legal⟩ := Bool.and_eq_true_iff.mp spec
  have : u = t := eq_of_beq eq
  subst u
  rw [ofType.eq_def]
  cases t <;> first | rfl | contradiction

/-- A finite descriptor satisfying the type judgment is the unique
    shape produced by the compiler for that type. -/
theorem generated {s : ObjectShape} {ty : Ty} (ok : describes rs s ty) : ofType rs ty = .ok s := by
  have original := ok
  rw [describes.eq_def] at ok
  split at ok <;> try contradiction
  · exact atom original
  · obtain ⟨eq, desc⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq eq
    exact array_of (generated desc)
  · rename_i a fs name args
    cases found : rs.find? (·.name == name) <;> simp only [found, Option.any_none, Option.any_some] at ok
    · contradiction
    rename_i r
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨repr_,owned⟩,cases_⟩,align⟩,len⟩,sub⟩ := ok
    have items : (r.fieldsAt args).mapM (fun f => ofType rs f.ty) = .ok fs := by
      refine (collected ..).mpr ⟨by simpa using len, ?_⟩
      intro field child pair
      obtain ⟨f, rfl, slot⟩ := field_pair pair
      exact generated (List.all_eq_true.mp sub (f,field.ty) slot)
    rw [ofType.eq_def]
    have valid : r.isCProduct := by simp [Record.isCProduct,repr_,owned,cases_]
    simp [Ty.isScalar, found, valid, items, align, bind, Except.bind, pure, Except.pure]
termination_by sizeOf s
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp_all; omega

theorem describes_iff : describes rs s ty ↔ ofType rs ty = .ok s :=
  ⟨generated, ObjectShape.ofType_describes⟩

theorem same_shape (left : describes rs s t) (right : describes rs child t) : s = child :=
  Except.ok.inj ((generated left).symm.trans (generated right))

private theorem product {rs : List Record} {args} (hit : rs.find? (·.name == name) = some r)
    (made : ofType rs (.named name args) = .ok (.product a fs)) :
    (r.fieldsAt args).mapM (fun f => ofType rs f.ty) = .ok fs := by
  rw [ofType.eq_def] at made
  by_cases repr_ : r.isCProduct
  · simp [Ty.isScalar, hit, repr_] at made
    obtain ⟨_, fields, done⟩ := Result.bind_ok made
    cases done; exact fields
  · simp [Ty.isScalar, hit, repr_] at made; cases made

theorem product_index {fs : List ObjectShape} {i : Nat} (hit : fs[i]? = some s) :
    (parts (.product a fs))[i]? = some (s,(ObjectShape.product a fs).layout.offsets[i]!) := by
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have bound : i < (parts (.product a fs)).length := by simp [parts,ObjectShape.product_offsets,inside]
  exact List.getElem?_eq_some_iff.mpr ⟨bound,by simp [parts,ObjectShape.product_offsets,inside]⟩

theorem field {rs : List Record} {i : Nat} (hit : rs.find? (·.name == name) = some r)
    (made : ofType rs (.named name args) = .ok (.product a fs)) (get : (r.fieldsAt args)[i]? = some f) :
    ofType rs f.ty = .ok fs[i]! ∧ (parts (.product a fs))[i]? = some (fs[i]!, (ObjectShape.product a fs).layout.offsets[i]!) := by
  obtain ⟨len, each⟩ := (collected ..).mp (product hit made)
  have inside : i < fs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp get).1
  rw [getElem!_pos fs i inside]
  have hit := getElem?_pos fs i inside
  exact ⟨each _ _ (paired.mpr ⟨i,get,hit⟩),product_index hit⟩

theorem by_name {fs : List Field} (hit : fs.findIdx? (·.name == name) = some i) :
    fs[i]? = some fs[i]! ∧ fs[i]!.name = name := by
  obtain ⟨bound, rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hit
  rw [getElem!_pos fs _ bound]
  exact ⟨getElem?_pos fs _ bound, eq_of_beq (List.findIdx_getElem (w := bound))⟩

end Vive.Core.Reference.ObjectCodec
