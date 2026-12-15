-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace Vive.Analysis

/-- An association list prepared for repeated lookups. -/
structure Associations (κ α : Type) where
  lookup : κ → Option α

namespace Associations

/-- The first entry wins, even before the caller establishes uniqueness. -/
abbrev ofList {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (xs : List (κ × α)) : Associations κ α :=
  ⟨fun k => xs.lookup k⟩

/-- Looking up the first matching position recovers the first matching value. -/
theorem lookup_first [Inhabited α] (xs : Array α) (p : α → Bool) :
    (xs.findIdx? p).map (xs[·]!) = xs.find? p := by
  rcases xs with ⟨ys⟩
  simp only [List.findIdx?_toArray,List.find?_toArray,List.getElem!_toArray]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.findIdx?_cons,List.find?_cons]
    cases p y <;> simp [Option.map_map,Function.comp_def,←ih]

/-- Index entries without allocating a list of key-value pairs. Earlier entries, including the initial table, win. -/
@[inline] def indexBy {κ α β : Type} [BEq κ] [Hashable κ] (key : α → κ) (value : α → β)
    (xs : List α) (initial : Std.HashMap κ β := .emptyWithCapacity xs.length) : Std.HashMap κ β :=
  xs.foldl (fun m x => m.insertIfNew (key x) (value x)) initial

/-- Extend a prepared index in declaration order. Earlier entries always win. -/
def extend {κ α : Type} [BEq κ] [Hashable κ] (slots : Std.HashMap κ α) (xs : List (κ × α)) : Std.HashMap κ α :=
  indexBy Prod.fst Prod.snd xs slots

theorem lookup_extend {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (slots : Std.HashMap κ α)
    (xs : List (κ × α)) (key : κ) :
    (extend slots xs)[key]? = slots[key]?.or (xs.lookup key) := by
  unfold extend indexBy
  induction xs generalizing slots with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    simp only [List.lookup_cons,List.foldl_cons,ih,Std.HashMap.getElem?_insertIfNew]
    by_cases eq : key = k
    · subst key
      simp only [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?]
      cases slots[k]? <;> simp
    · simp [beq_eq_false_iff_ne.mpr eq,Ne.symm eq]

theorem lookup_indexBy {κ α β : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (key : α → κ) (value : α → β) (xs : List α) (k : κ) :
    (indexBy key value xs)[k]? = (xs.find? (fun x => key x == k)).map value := by
  have entries : indexBy key value xs =
      extend (.emptyWithCapacity xs.length) (xs.map (fun x => (key x,value x))) := by
    simp [indexBy,extend,List.foldl_map]
  rw [entries,lookup_extend]
  clear entries
  simp only [Std.HashMap.getElem?_emptyWithCapacity,Option.none_or]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.lookup_cons,List.find?_cons,BEq.comm (a := k)]
    cases key x == k <;> simp [ih]

def table {κ α : Type} [BEq κ] [Hashable κ] (xs : List (κ × α)) : Std.HashMap κ α :=
  extend (.emptyWithCapacity xs.length) xs

theorem lookup_table {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (xs : List (κ × α)) (k : κ) :
    (table xs)[k]? = xs.lookup k := by
  simp [table,lookup_extend]

private def indexed {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (xs : List (κ × α)) : Associations κ α :=
  let byKey := table xs
  ⟨fun k => byKey[k]?⟩

@[csimp] private theorem ofList_eq : @ofList = @indexed := by
  funext κ α _ _ _ xs
  unfold ofList indexed
  congr 1
  funext key
  exact (lookup_table xs key).symm

end Associations
end Vive.Analysis
