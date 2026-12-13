-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Keys

abbrev Member := Vive.Core.Field × Nat

def positions (r : Record) (args : List Ty) : List Member :=
  let xs := (r.fieldsAt args).zipIdx
  if r.hasOrderProjection then xs.filter (fun x => x.1.isOrderField) else xs

theorem positions_fields (r : Record) (args : List Ty) : (positions r args).map Prod.fst = r.orderFieldsAt args := by
  have all (xs : List Vive.Core.Field) (k : Nat) : (xs.zipIdx k).map Prod.fst = xs := by
    induction xs generalizing k <;> simp_all
  have selected (xs : List Vive.Core.Field) (k : Nat) :
      ((xs.zipIdx k).filter fun x => x.1.isOrderField).map Prod.fst = xs.filter (·.isOrderField) := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih => cases h : x.isOrderField <;> simp [h,ih]
  unfold positions Record.orderFieldsAt
  split <;> first | apply all | apply selected

mutual
  /-- The declarative key of a nominal type interpreted at its physical
      object shape, with designated order fields or the full product. -/
  inductive Declared (records : List Record) : Ty → ObjectShape → Key → Prop
    | word : Declared records .word (.scalar .word) .word
    | octet : Declared records .octet (.scalar .octet) (.integer IntDomain.octet.rep)
    | integer : Declared records (.integer d) (.scalar (.integer d)) (.integer d.storage.rep)
    | product (found : records.find? (·.name == name) = some r) (count : (r.fieldsAt args).length = fs.length)
        (columns : Selected records fs (positions r args) key) :
        Declared records (.named name args) (.product align fs) key

  inductive Selected (records : List Record) : List ObjectShape → List Member → Key → Prop
    | done : Selected records fs [] .unit
    | field {i : Nat} (layout : fs[i]? = some shape) (part : Declared records f.ty shape child)
        (more : Selected records fs rest tail) : Selected records fs ((f,i)::rest) (.member i child tail)
end

abbrev Reader (rs : List Record) (sh : ObjectShape) (ty : Ty) := Option {k // Declared rs ty sh k}

private def readFields (rs : List Record) (fs : List ObjectShape)
    (child : (sh : ObjectShape) → sh ∈ fs → (ty : Ty) → Reader rs sh ty) (members : List Member) :
    Option {k // Selected rs fs members k} :=
  match members with
  | [] => some ⟨.unit,.done⟩
  | (f,i)::tail => do
    match at_ : fs[i]? with
    | none => none
    | some sh =>
      let k ← child sh (List.mem_of_getElem? at_) f.ty
      let rest ← readFields rs fs child tail
      return ⟨.member i k.val rest.val,.field at_ k.property rest.property⟩

def readKey (rs : List Record) (sh : ObjectShape) (ty : Ty) : Reader rs sh ty :=
  match sh,ty with
  | .scalar .word,.word => some ⟨.word,.word⟩
  | .scalar .octet,.octet => some ⟨.integer IntDomain.octet.rep,.octet⟩
  | .scalar (.integer a),.integer d =>
    if h : d = a then some ⟨.integer a.storage.rep,h ▸ .integer⟩ else none
  | .product _ fs,.named name args => do
    match hit : rs.find? (·.name == name) with
    | none => none
    | some r =>
      if count : (r.fieldsAt args).length = fs.length then
        let key ← readFields rs fs (fun elt _inside t => readKey rs elt t) (positions r args)
        return ⟨key.val,.product hit count key.property⟩
      else none
  | _,_ => none
termination_by sizeOf sh
decreasing_by
  have bound := List.sizeOf_lt_of_mem _inside
  simp
  omega

end Keys

end ViveProofs.Libraries.IndexedSort
