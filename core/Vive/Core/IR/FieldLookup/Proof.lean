-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.FieldLookup

namespace Vive.Core
open Record.fieldType? (locate)

private theorem locate_eq (fs : List Field) (name : String) (offset : Nat) :
    locate name offset fs =
      (fs.findIdx? (·.name == name)).map fun i => (offset+i,fs[i]!.ty) := by
  induction fs generalizing offset with
  | nil => rfl
  | cons f fs ih =>
    rw [locate,List.findIdx?_cons]
    by_cases hit : f.name = name
    · simp [hit]
    · simp only [beq_iff_eq,hit,↓reduceIte,ih]
      cases fs.findIdx? (·.name == name) <;> simp [getElem!_def,Nat.add_assoc,Nat.add_comm 1]

theorem Record.fieldType?_empty (r : Record) (name : String) :
    r.fieldType? [] name = (r.fields.findIdx? (·.name == name)).map fun i => (i,r.fields[i]!.ty) := by
  simp [fieldType?,locate_eq]

theorem Record.fieldType?_eq (r : Record) (args : List Ty) (name : String) :
    r.fieldType? args name =
      ((r.fieldsAt args).findIdx? (·.name == name)).map fun i => (i,(r.fieldsAt args)[i]!.ty) := by
  have position : (r.fieldsAt args).findIdx? (·.name == name) = r.fields.findIdx? (·.name == name) := by
    simp [fieldsAt,List.findIdx?_map,Function.comp_def]
  simp only [fieldType?,locate_eq,position,Nat.zero_add]
  cases h : r.fields.findIdx? (·.name == name) with
  | none => simp
  | some i =>
    obtain ⟨bound,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    cases args <;> simp [fieldsAt,bound,Ty.subst_empty]

theorem Record.fieldType?_zipIdx (r : Record) (args : List Ty) (name : String) :
    r.fieldType? args name =
      ((r.fieldsAt args).zipIdx.find? (·.1.name == name)).map fun (f,i) => (i,f.ty) := by
  rw [fieldType?_eq,List.findIdx?_eq_fst_find?_zipIdx]
  change (((r.fieldsAt args).zipIdx.find? (·.1.name == name)).map (·.2)).map _ = _
  cases hit : (r.fieldsAt args).zipIdx.find? (·.1.name == name) with
  | none => rfl
  | some pair =>
    obtain ⟨f,i⟩ := pair
    have cell := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    simp [getElem!_def,cell]

end Vive.Core
