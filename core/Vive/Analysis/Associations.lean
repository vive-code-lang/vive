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

/-- Extend a prepared index in declaration order. Earlier entries always win. -/
def extend {κ α : Type} [BEq κ] [Hashable κ] (slots : Std.HashMap κ α) (xs : List (κ × α)) : Std.HashMap κ α :=
  xs.foldl (fun m pair => m.insertIfNew pair.1 pair.2) slots

theorem lookup_extend {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (slots : Std.HashMap κ α)
    (xs : List (κ × α)) (key : κ) :
    (extend slots xs)[key]? = slots[key]?.or (xs.lookup key) := by
  unfold extend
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

private def indexed {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (xs : List (κ × α)) : Associations κ α :=
  let byKey := extend {} xs
  ⟨fun k => byKey[k]?⟩

@[csimp] private theorem ofList_eq : @ofList = @indexed := by
  funext κ α _ _ _ xs
  unfold ofList indexed
  congr 1
  funext key
  simp [lookup_extend]

end Associations
end Vive.Analysis
