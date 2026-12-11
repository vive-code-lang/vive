-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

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

/-- Specialize a walk over names. A short walk reads the list directly.
    Wider walks share one set across all queries. -/
abbrev NameIndex.withMembers (_width : Nat) (names : List String) (read : (String → Bool) → α) :=
  read names.contains

@[inline] private def preparedMembers (width : Nat) (names : List String) (read : (String → Bool) → α) :=
  if width ≤ 32 then read names.contains else
    let known := Std.HashSet.ofList names
    read known.contains

@[csimp] private theorem NameIndex.withMembers_eq : @NameIndex.withMembers = @preparedMembers := by
  funext α width names read
  unfold preparedMembers
  split
  · rfl
  · exact congrArg read (funext fun _ => Std.HashSet.contains_ofList.symm)

end Vive.Analysis
