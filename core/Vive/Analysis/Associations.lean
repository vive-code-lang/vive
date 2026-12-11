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

private def indexed {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (xs : List (κ × α)) : Associations κ α :=
  let byKey := xs.foldr (fun pair (m : Std.HashMap κ α) => m.insert pair.1 pair.2) {}
  ⟨fun k => byKey[k]?⟩

@[csimp] private theorem ofList_eq : @ofList = @indexed := by
  funext κ α _ _ _ xs
  unfold ofList indexed
  congr 1
  funext key
  induction xs with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    simp only [List.lookup_cons,List.foldr_cons,Std.HashMap.getElem?_insert]
    rw [Bool.beq_comm (a := k)]
    cases (key == k) <;> simp [ih]

end Associations
end Vive.Analysis
