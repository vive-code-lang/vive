-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Object.Tree
import ViveProofs.Packages.Enumeration

/-! Field lookup on the JSON objects built by Lean's encoders. The
    last insertion at a repeated key supplies its value. -/
namespace ViveProofs.Wire.Object
open Lean
open ObjectTree (Sorted Tree)

abbrev Fields := List (String × Json)

def Valid : Json → Prop
  | .obj tree => Sorted (ObjectTree.rows tree)
  | _ => False

def rows : Json → Fields
  | .obj t => ObjectTree.rows t
  | _ => []

variable {j : Json} {k name : String} {v item : Json} {xs : Fields}

theorem obtained (h : Valid j) : ∃ t, j = .obj t := by cases j <;> simp_all [Valid]

theorem get (h : Valid j) : j.getObjVal? name = .ok v ↔ (name,v) ∈ rows j := by
  obtain ⟨t,rfl⟩ := obtained h
  change _ ↔ (name,v) ∈ ObjectTree.rows t
  rw [←ObjectTree.find h]
  unfold Json.getObjVal?
  cases h : t.find compare name <;> simp [pure,Except.pure,throw, h]

theorem updated (h : Valid j) : Valid (j.setObjVal! k v) ∧
    (∀ row, row ∈ rows (j.setObjVal! k v) ↔ row = (k,v) ∨ (row.1 ≠ k ∧ row ∈ rows j)) := by
  obtain ⟨t,rfl⟩ := obtained h
  have put := ObjectTree.insert (n := k) (u := v) h
  exact ⟨put.sorted,put.mem⟩

theorem set_valid (h : Valid j) : Valid (j.setObjVal! k v) := (updated h).1

theorem set (h : Valid j) :
    (j.setObjVal! k v).getObjVal? name = .ok item ↔
      (name = k ∧ item = v) ∨ (name ≠ k ∧ j.getObjVal? name = .ok item) := by
  rw [get (set_valid h), (updated h).2,Prod.mk.injEq,get h]

private def build (xs : Fields) :=
  xs.foldl (fun (t : Tree Json) row => t.insert compare row.1 row.2) .leaf

private theorem encode (xs : Fields) : Json.mkObj xs = .obj (build xs) := by simp [Json.mkObj,build,Id.run]

theorem last (xs : Fields) (k : String) (v : Json) :
    Json.mkObj (xs ++ [(k,v)]) = (Json.mkObj xs).setObjVal! k v := by
  simp [encode,build,Json.setObjVal!]

@[simp] theorem valid (xs : Fields) : Valid (Json.mkObj xs) := by
  induction xs using Packages.fromLast with
  | nil => exact .nil
  | append_singleton xs row ih =>
    obtain ⟨k,v⟩ := row
    rw [last]
    exact set_valid ih

theorem lookup : (Json.mkObj xs).getObjVal? name = .ok v ↔ xs.reverse.lookup name = some v := by
  induction xs using Packages.fromLast with
  | nil => rw [get (valid [])]; simp [rows,encode,build,ObjectTree.rows]
  | append_singleton xs row ih =>
    obtain ⟨k,item⟩ := row
    rw [last,set (valid xs)]
    by_cases eq : name = k
    · simp [eq,List.lookup,eq_comm]
    · have skip : (name == k) = false := by simp [eq]
      simp [eq,ih,List.lookup,skip]

theorem value (h : xs.reverse.lookup name = some v) : (Json.mkObj xs).getObjVal? name = .ok v := lookup.mpr h

private theorem member (keys : (xs.map Prod.fst).Nodup) : xs.lookup name = some v ↔ (name,v) ∈ xs := by
  induction xs with
  | nil => simp
  | cons row xs ih =>
    obtain ⟨k,item⟩ := row
    rw [List.map_cons,List.nodup_cons] at keys
    by_cases hit : name = k
    · have absent : (k,v) ∉ xs := fun m => keys.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp [List.lookup,hit,absent,eq_comm]
    · have skip : (name == k) = false := by simp [hit]
      simp [List.lookup,hit,skip,ih keys.2]

theorem field (keys : (xs.map Prod.fst).Nodup) : (Json.mkObj xs).getObjVal? name = .ok v ↔ (name,v) ∈ xs := by
  rw [lookup,member (by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr keys),List.mem_reverse]

theorem pairs (keys : (xs.map Prod.fst).Nodup) (row : String × Json) : row ∈ rows (Json.mkObj xs) ↔ row ∈ xs := by
  obtain ⟨k,x⟩ := row
  rw [←get (valid xs),field keys]

theorem fold (t : Tree Json) :
    t.fold (fun acc k v => (k,v) :: acc) [] = (rows (.obj t)).reverse := by
  rw [ObjectTree.fold]
  change (ObjectTree.rows t).foldl (fun s p => id p :: s) [] = _
  rw [List.foldl_flip_cons_eq_append,List.map_id,List.append_nil]
  rfl

end ViveProofs.Wire.Object
