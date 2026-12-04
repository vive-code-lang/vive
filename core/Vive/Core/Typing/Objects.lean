-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object
import Vive.Core.IR.RecordForms
import Vive.Core.Result

/-! An inline object descriptor follows the complete declared type,
    including array bounds, product alignment and the type of each field.
    Comparing a supplied descriptor descends through its own finite tree. -/
namespace Vive.Core.ObjectShape

mutual
  private def eqShape : ObjectShape → ObjectShape → Bool
    | .scalar a, .scalar b => a == b
    | .array i a, .array j b => i == j && eqShape a b
    | .product i a, .product j b => i == j && eqFields a b
    | _, _ => false
  private def eqFields : List ObjectShape → List ObjectShape → Bool
    | [], [] => true
    | x::xs, y::ys => eqShape x y && eqFields xs ys
    | _, _ => false
end

private theorem eqShape_iff (a b : ObjectShape) : eqShape a b = true ↔ a = b := by
  induction a using ObjectShape.rec (motive_2 := fun xs => ∀ ys, eqFields xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> simp [eqFields]
  case cons _ _ _ _ ys => cases ys <;> simp_all [eqFields]
  all_goals cases b <;> simp_all [eqShape]

instance : DecidableEq ObjectShape := fun a b => decidable_of_iff (eqShape a b) (eqShape_iff a b)

deriving instance DecidableEq for Layout, Opening, Projection, LoanExtent

private def atom (t : Ty) := t.isScalar || (t matches .var _)

def describes (rs : List Record) : ObjectShape → Ty → Bool
  | .scalar u, t => u == t && atom t
  | .array n shape, .array m t => n == m && describes rs shape t
  | .product align shapes, .named name args =>
    (rs.find? (·.name == name)).any fun r =>
      let ts := (r.fieldsAt args).map (·.ty)
      r.reprC && !r.isHostOwned && r.cases.isEmpty && align == r.alignment.getD 1 &&
        shapes.length == ts.length && (shapes.attach.zip ts).all fun (s,t) => describes rs s.val t
  | _, _ => false
termination_by s _ => sizeOf s
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem s.property
    simp; omega

private theorem children {fs : List Field}
    (made : fs.mapM (fun f => ofType rs f.ty) = .ok shapes) :
    shapes.length = fs.length ∧ ∀ i : Nat, ∀ x t, shapes[i]? = some x →
      (fs.map (·.ty))[i]? = some t → ofType rs t = .ok x := by
  induction fs generalizing shapes with
  | nil => cases made; simp
  | cons f fs ih =>
    rw [List.mapM_cons] at made
    obtain ⟨s, one, made⟩ := Result.bind_ok made
    obtain ⟨ss, rest, done⟩ := Result.bind_ok made
    cases done
    obtain ⟨length, each⟩ := ih rest
    refine ⟨by simp [length], ?_⟩
    rintro (_ | i) x t hit src
    · cases hit; cases src; exact one
    · exact each i x t hit src

/-- In any declaration table, every object description produced
    by the compiler is valid for exactly the requested type. -/
theorem ofType_describes (made : ofType rs t = .ok obj) : describes rs obj t := by
  rw [ofType.eq_def] at made
  by_cases scalar : t.isScalar
  · simp only [scalar, if_true] at made
    cases made
    simp [describes, atom, scalar]
  · simp only [scalar, Bool.false_eq_true, ↓reduceIte, pure_bind] at made
    cases t with
    | var n =>
      cases made
      simp [describes, atom]
    | array n elem =>
      obtain ⟨x, nested, done⟩ := Result.bind_ok made
      cases done
      simp only [describes, beq_self_eq_true, Bool.true_and]
      exact ofType_describes nested
    | named name args =>
      dsimp only at made
      split at made <;> try contradiction
      rename_i r hit
      by_cases c : r.isCProduct
      · simp [c] at made
        obtain ⟨shapes, fields, done⟩ := Result.bind_ok made
        cases done
        obtain ⟨count, each⟩ := children fields
        have valid := c
        simp only [Record.isCProduct,Bool.and_eq_true,Bool.not_eq_true'] at valid
        obtain ⟨⟨visible,owned⟩,cases_⟩ := valid
        rw [describes, hit]
        simp only [Option.any_some, visible, owned, cases_, Bool.not_false, count, List.length_map, beq_self_eq_true,
          Bool.true_and, List.all_eq_true]
        rintro ⟨s,ty⟩ mem
        obtain ⟨i, inside, both⟩ := List.mem_iff_getElem.mp mem
        rw [List.getElem_zip] at both
        obtain ⟨k, target⟩ := Prod.mk.inj both
        have range : i < shapes.length := by simpa [← count] using inside
        have obj_ : shapes[i]? = some s.val := by simp [← k, range]
        have ty_ : ((r.fieldsAt args).map (·.ty))[i]? = some ty := by simp [← target, ← count, range]
        exact ofType_describes (each i _ _ obj_ ty_)
      · simp only [c, Bool.false_eq_true, ↓reduceIte] at made
        cases made
    | _ => contradiction
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem s.property
    simp_all; omega

end Vive.Core.ObjectShape
