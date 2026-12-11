-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex

namespace Vive.Analysis.NameIndex

/-- Process all entries for each name in their original order. Each result
    is computed on first use and shared by subsequent lookups. -/
def group (key : α → String) (items : List α) (build : List α → β) : NameIndex β :=
  ⟨fun name => build (items.filter fun item => key item == name)⟩

private def row (build : List α → β) (xs : List α) :=
  (xs,Thunk.mk fun _ => build xs)

private def rows (key : α → String) (items : List α) (build : List α → β) :
    Std.HashMap String (List α × Thunk β) :=
  let empty := row build []
  items.foldr (fun item out => out.alter (key item) fun prev =>
    some (row build (item :: (prev.getD empty).1))) {}

private theorem rows_eq (key : α → String) (items : List α) (build : List α → β) (name : String) :
    (rows key items build).getD name (row build []) =
      row build (items.filter fun item => key item == name) := by
  induction items with
  | nil => simp [rows]
  | cons x xs ih =>
    change ((rows key xs build).alter (key x) _).getD name _ = _
    rw [Std.HashMap.getD_alter,List.filter_cons]
    by_cases hit : key x = name
    · subst name
      simp only [beq_self_eq_true,ite_true,Option.getD_some]
      rw [← Std.HashMap.getD_eq_getD_getElem?,ih]
      rfl
    · simp [hit,ih]

private def preparedGroups (key : α → String) (items : List α) (build : List α → β) : NameIndex β :=
  let groups := rows key items build
  let empty := row build []
  ⟨fun name => (groups.getD name empty).2.get⟩

@[csimp] private theorem group_eq : @group = @preparedGroups := by
  funext α β key items build
  unfold group preparedGroups
  congr 1
  funext name
  rw [rows_eq]
  rfl

end Vive.Analysis.NameIndex
