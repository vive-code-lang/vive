-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace Vive.Analysis

structure NameIndex (α : Type) where
  get : String → α

/-- Look up a batch of names in declaration order, even before uniqueness is checked. -/
abbrev NameIndex.first (key : α → String) (items : List α) : NameIndex (Option α) :=
  ⟨fun name => items.find? (fun item => key item == name)⟩

private def preparedLookup (key : α → String) (items : List α) : NameIndex (Option α) :=
  let slots := items.foldr (fun item (m : Std.HashMap String α) => m.insert (key item) item) {}
  ⟨fun name => slots[name]?⟩

@[csimp] private theorem NameIndex.first_eq : @NameIndex.first = @preparedLookup := by
  funext α key items
  unfold NameIndex.first preparedLookup
  congr 1
  funext name
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    cases (key item == name) <;> simp [ih]

end Vive.Analysis
