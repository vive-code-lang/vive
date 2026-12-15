-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations

namespace Vive.Analysis

structure NameIndex (α : Type) where
  get : String → α

/-- Look up a batch of names in declaration order, even before uniqueness is checked. -/
abbrev NameIndex.first (key : α → String) (items : List α) : NameIndex (Option α) :=
  ⟨fun name => items.find? (fun item => key item == name)⟩

private def preparedLookup (key : α → String) (items : List α) : NameIndex (Option α) :=
  let slots := Associations.indexBy key id items
  ⟨fun name => slots[name]?⟩

@[csimp] private theorem NameIndex.first_eq : @NameIndex.first = @preparedLookup := by
  funext α key items
  unfold NameIndex.first preparedLookup
  congr 1
  funext name
  simp [Associations.lookup_indexBy]

/-- Reject a repeated declaration while building the shared lookup for further checks. -/
@[specialize] def NameIndex.checked (what : String) (key : α → String) (items : List α) :
    Except String (NameIndex (Option α)) :=
  go (.emptyWithCapacity items.length) items
where
  @[specialize] go (seen : Std.HashMap String α) : List α → Except String (NameIndex (Option α))
    | [] => .ok ⟨fun name => seen[name]?⟩
    | x :: xs =>
      let name := key x
      let added := seen.containsThenInsertIfNew name x
      if added.1 then .error s!"duplicate {what} '{name}'" else go added.2 xs

namespace NameIndex

private theorem checked_go_iff (what : String) (key : α → String) (seen : Std.HashMap String α) (xs : List α) :
    checked.go what key seen xs = .ok index ↔ (xs.map key).Nodup ∧
      (∀ x ∈ xs, seen.contains (key x) = false) ∧ NameIndex.mk (fun n => (Associations.indexBy key id xs seen)[n]?) = index := by
  induction xs generalizing seen with
  | nil => simp [checked.go,Associations.indexBy]
  | cons x xs ih =>
    cases present : seen.contains (key x) <;>
      simp [checked.go,ih,Associations.indexBy,present,List.mem_map,forall_and,
        eq_comm (a := key x),and_assoc,and_left_comm]

/-- The index admits exactly the keys with no repeats and agrees with a source-order search. -/
theorem checked_iff {key : α → String} :
    checked what key items = .ok index ↔ (items.map key).Nodup ∧ first key items = index := by
  simp [checked,checked_go_iff,first,Associations.lookup_indexBy]

end NameIndex
end Vive.Analysis
