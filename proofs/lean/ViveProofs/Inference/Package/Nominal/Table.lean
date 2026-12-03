-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Query

/-! A decoded object field has exactly the named entries supplied
    by its constructor, each interpreted by the requested reader. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Std (HashMap)
open Json (field?)
open Vive.Core.Result (bind_ok)

variable {α : Type} {decode : String → Lean.Json → Result α}

private theorem lookup (obj : Json.Object doc) (read : jsonPairs doc = .ok xs) (k : String) :
    xs.reverse.lookup k = field? doc k := by
  have mem (v) : (k,v) ∈ xs ↔ field? doc k = some v := by
    cases doc <;> try contradiction
    rw [Effects.Package.Transport.listing] at read
    cases Except.ok.inj read
    rw [List.mem_reverse,Json.field_obj,Json.Tree.find_iff _ obj]
  apply Option.ext
  intro v
  change _ = some v ↔ _ = some v
  rw [←Json.get]
  refine ⟨fun h => (mem v).mp (Json.member_of_get h),fun h => Json.get_value ((mem v).mpr h) ?_⟩
  intro w hit
  exact Option.some.inj (((mem w).mp hit).symm.trans h)

private def put (decode : String → Lean.Json → Result α) (state : HashMap String α) (row : String × Lean.Json) := do
  return state.insert row.1 (← decode row.1 row.2)

private theorem fold (xs : Json.Fields) (run : xs.foldlM (put decode) state = .ok out) (k : String) :
    out[k]?.map Except.ok = ((xs.reverse.lookup k).map (decode k)).or (state[k]?.map Except.ok) := by
  induction xs generalizing state with
  | nil => cases run; simp
  | cons p xs ih =>
    obtain ⟨n,v⟩ := p
    rw [List.foldlM_cons] at run
    obtain ⟨_,first,rest⟩ := bind_ok run
    obtain ⟨a,read,first⟩ := bind_ok first
    cases first
    change decode n v = .ok a at read
    rw [ih rest,List.reverse_cons,List.lookup_append,List.lookup_cons,HashMap.getElem?_insert]
    cases xs.reverse.lookup k <;> cases h : k == n <;> simp_all [eq_comm (a := n)]

theorem decoded {doc : Lean.Json} (ok : readTable doc key decode opt = .ok out)
    (has : out[k]? = some v) : ∃ row, decode k row = .ok v := by
  unfold readTable at ok
  split at ok
  · split at ok <;> try contradiction
    cases ok
    simp at has
  obtain ⟨rows,_,done⟩ := bind_ok ok
  have all := fold rows (decode := decode) (state := {}) done k
  rw [has] at all
  simp at all
  cases hit : rows.reverse.lookup k <;> simp [hit] at all
  exact ⟨_,all.symm⟩

theorem projection {doc : Lean.Json} (ok : readTable doc key decode opt = .ok out)
    (hit : field? doc key = some obj) (valid : Json.Object obj) (k : String) :
    out[k]?.map Except.ok = (field? obj k).map (decode k) := by
  unfold readTable at ok
  have eq : doc.getObjVal? key = .ok obj := by
    unfold field? at hit
    cases h : doc.getObjVal? key <;> simp [h,Except.toOption] at hit
    rw [hit]
  rw [eq] at ok
  obtain ⟨rows,read,done⟩ := bind_ok ok
  have all := fold rows (decode := decode) (state := {}) done k
  simpa [lookup valid read k] using all

theorem absent {doc : Lean.Json} (ok : readTable doc key decode opt = .ok out)
    (miss : field? doc key = none) : out = {} := by
  unfold readTable at ok
  unfold field? at miss
  cases h : doc.getObjVal? key <;> simp [h,Except.toOption] at miss ok
  cases opt <;> simp_all

theorem project {doc : Lean.Json} (ok : readTable doc key decode opt = .ok out)
    (hit : field? doc key = some obj) (valid : Json.Object obj) (k : String) (v : α) :
    out[k]? = some v ↔ ∃ row, field? obj k = some row ∧ decode k row = .ok v := by
  have eq := projection ok hit valid k
  rw [←Option.map_eq_some]
  change _ ↔ (field? obj k).map (decode k) = some (.ok v)
  rw [←eq]
  simp

theorem name_object (m : HashMap String String) (k : String) (v : Lean.Json) :
    field? (nameObject m) k = some v ↔ ∃ name, m[k]? = some name ∧ v = .str name := by
  let xs := m.toList.map fun (k,n) => (k,Lean.Json.str n)
  change field? (Lean.Json.mkObj xs) k = some v ↔ _
  have mem (j : Lean.Json) : (k,j) ∈ xs ↔ ∃ name, m[k]? = some name ∧ j = .str name := by
    constructor
    · intro h
      obtain ⟨⟨key,n⟩,has,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨n,HashMap.mem_toList_iff_getElem?_eq_some.mp has,rfl⟩
    · rintro ⟨n,hit,rfl⟩
      exact List.mem_map.mpr ⟨(k,n),HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩
  refine ⟨fun hit => (mem v).mp (Json.member_of_get hit),fun h => Json.get_value ((mem v).mpr h) ?_⟩
  intro j has
  obtain ⟨_,read,rfl⟩ := (mem j).mp has
  obtain ⟨_,other,rfl⟩ := h
  cases Option.some.inj (read.symm.trans other)
  rfl

theorem name_table {doc : Lean.Json} (ok : readNames doc key opt = .ok out)
    (hit : field? doc key = some (nameObject names)) (k : String) : out[k]? = names[k]? := by
  apply Option.ext
  intro n
  change _ = some n ↔ _ = some n
  rw [project ok hit (Json.object _)]
  constructor
  · rintro ⟨j,has,read⟩
    obtain ⟨_,slot,rfl⟩ := (name_object ..).mp has
    cases read
    exact slot
  · intro slot
    exact ⟨.str n,(name_object ..).mpr ⟨n,slot,rfl⟩,rfl⟩

end ViveProofs.Inference.Package.Nominal
