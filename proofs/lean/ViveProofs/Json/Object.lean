-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Json.Insert

/-! The actual JSON object constructor uses last-write-wins lookup.
    Values can be arbitrary JSON, including further constructed objects. -/
namespace ViveProofs.Json
open Tree (Tree Entry Valid entries)
open Lean (RBNode)

abbrev Fields := List (String × Lean.Json)
abbrev field? (j : Lean.Json) (k : String) := (j.getObjVal? k).toOption

def Object : Lean.Json → Prop
  | .obj t => Valid t
  | _ => False

private def build (xs : List (Entry α)) (t : Tree α) := xs.foldl (fun s p => s.insert compare p.1 p.2) t

private theorem build_valid (xs : List (Entry α)) (ok : Valid t) : Valid (build xs t) := by
  induction xs generalizing t with
  | nil => exact ok
  | cons p _ ih => exact ih (ok.insert p.1 p.2)

private theorem build_find (xs : List (Entry α)) (ok : Valid t) :
    (build xs t).find compare k = (xs.reverse.lookup k).or (t.find compare k) := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨n,v⟩ := p
    change (build xs (t.insert compare n v)).find compare k = _
    rw [ih (ok.insert n v),Tree.find_insert ok,List.reverse_cons,List.lookup_append,List.lookup_cons]
    cases h : (k == n) <;> cases xs.reverse.lookup k <;> simp_all [List.lookup_cons]

private theorem built (xs : Fields) : Lean.Json.mkObj xs = .obj (build xs .leaf) := by
  simp [Lean.Json.mkObj,build,Id.run]

private theorem empty : Valid (.leaf : Tree α) := by simp [Valid,entries,Tree.Ordered]

theorem field_obj (t : Tree Lean.Json) (k) : field? (.obj t) k = t.find compare k := by
  simp only [field?,Lean.Json.getObjVal?]
  cases t.find compare k <;> rfl

theorem object (xs : Fields) : Object (Lean.Json.mkObj xs) := by rw [built]; exact build_valid xs empty

theorem get (xs : Fields) (k : String) : field? (Lean.Json.mkObj xs) k = xs.reverse.lookup k := by
  rw [built,field_obj,build_find xs empty]
  simp [RBNode.find]

theorem Object.set (ok : Object j) (k v) : Object (j.setObjVal! k v) := by
  cases j <;> try contradiction
  exact Valid.insert ok k v

theorem get_set (ok : Object j) (k v n) :
    field? (j.setObjVal! k v) n = if n = k then some v else field? j n := by
  cases j <;> try contradiction
  simp only [Lean.Json.setObjVal!,field_obj]
  exact Tree.find_insert ok _ _ _

theorem member_of_get (h : field? (Lean.Json.mkObj xs) k = some v) : (k,v) ∈ xs := by
  rw [get,List.lookup_eq_some_iff] at h
  obtain ⟨_,_,eq,_⟩ := h
  rw [←List.mem_reverse,eq]
  simp

theorem has_key (xs : Fields) (k : String) : (field? (Lean.Json.mkObj xs) k).isSome ↔ ∃ v, (k,v) ∈ xs := by
  simp [get,List.lookup_isSome_iff]

theorem get_value (hit : (k,v) ∈ xs) (same : ∀ w, (k,w) ∈ xs → w = v) :
    field? (Lean.Json.mkObj xs) k = some v := by
  have has := (has_key _ _).mpr ⟨v,hit⟩
  obtain ⟨w,eq⟩ := Option.isSome_iff_exists.mp has
  exact eq.trans (congrArg some (same w (member_of_get eq)))

theorem object_iff (xs : Fields) (unique : (xs.map Prod.fst).Nodup) :
    field? (Lean.Json.mkObj xs) k = some v ↔ (k,v) ∈ xs := by
  refine ⟨member_of_get,fun mem => get_value mem ?_⟩
  intro w hit
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl|m <;> rcases List.mem_cons.mp hit with h|h
    · exact (Prod.mk.inj h).2
    · exact (no (List.mem_map.mpr ⟨_,h,rfl⟩)).elim
    · cases h
      exact (no (List.mem_map.mpr ⟨_,m,rfl⟩)).elim
    · exact ih rest m h

private theorem keys (ok : Valid t) : ((entries t).map Prod.fst).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h => Tree.Before.ne h) ok)

private theorem lookup (t : Tree Lean.Json) (ok : Valid t) (k : String) :
    (entries t).reverse.lookup k = t.find compare k := by
  apply Option.ext
  intro v
  change _ = some v ↔ _ = some v
  rw [←get,object_iff _ (keys ok),Tree.find_iff _ ok]

private theorem merge_eq (left right : Tree Lean.Json) :
    (Lean.Json.obj left).mergeObj (.obj right) = .obj (build (entries right) left) := by
  simp only [Lean.Json.mergeObj,Tree.fold]
  rfl

theorem Object.merge (left : Object x) (right : Object y) : Object (x.mergeObj y) := by
  cases x <;> try contradiction
  cases y <;> try contradiction
  rw [merge_eq]
  exact build_valid _ left

/-- Merging two JSON objects selects the right-hand value on keys
    that occur in both inputs. -/
theorem get_merge (left : Object x) (right : Object y) :
    field? (x.mergeObj y) k = (field? y k).or (field? x k) := by
  cases x <;> try contradiction
  cases y <;> try contradiction
  rw [merge_eq,field_obj,field_obj,field_obj,build_find _ left,lookup _ right]

theorem merge_field (left : Object x) : x.mergeObj (Lean.Json.mkObj [(k,v)]) = x.setObjVal! k v := by
  cases x <;> try contradiction
  rfl

/-- A valid JSON object has the indicated optional field value. -/
def Carries (k : String) (v : Option Lean.Json) (j : Lean.Json) := Object j ∧ field? j k = v

theorem Carries.set (h : Carries k v j) (other : k ≠ name) : Carries k v (j.setObjVal! name x) := by
  exact ⟨h.1.set _ _,by rw [Json.get_set h.1,if_neg other]; exact h.2⟩

theorem Carries.append_when (c : Prop) [Decidable c] (other : k ≠ name) (h : Carries k v j) :
    Carries k v (if c then j else j.mergeObj (Lean.Json.mkObj [(name,x)])) := by
  rw [Json.merge_field h.1]
  split <;> first | exact h | exact h.set other

theorem Carries.set_when (c : Prop) [Decidable c] (other : k ≠ name) (h : Carries k v j) :
    Carries k v (if c then j else j.setObjVal! name x) := by split <;> first | exact h | exact h.set other

theorem Carries.insert_when (c : Prop) [Decidable c] (x : Lean.Json) (h : Carries k none j) :
    Carries k (if c then none else some x) (if c then j else j.mergeObj (Lean.Json.mkObj [(k,x)])) := by
  rw [Json.merge_field h.1]
  split
  · exact h
  · exact ⟨h.1.set _ _,by rw [Json.get_set h.1,if_pos rfl]⟩

end ViveProofs.Json
