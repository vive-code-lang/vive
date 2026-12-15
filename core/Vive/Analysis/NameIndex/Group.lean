-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Analysis.Tables
import Vive.Analysis.Associations.Map

namespace Vive.Analysis.NameIndex

/-- Process all entries for each name in their original order. Each result
    is computed on first use and shared by subsequent lookups. -/
def group (key : α → String) (items : List α) (build : List α → β) : NameIndex β :=
  ⟨fun name => build (items.filter fun item => key item == name)⟩

@[inline] private def preparedGroups (key : α → String) (items : List α) (build : List α → β) : NameIndex β :=
  let delay := fun xs => Thunk.mk fun _ => build xs
  let empty := delay []
  match items with
  | [] => ⟨fun _ => empty.get⟩
  | _ =>
    let groups := (groupRows items fun x => (key x,x)).map fun _ xs => delay xs
    ⟨fun name => (groups.getD name empty).get⟩

@[csimp] private theorem group_eq : @group = @preparedGroups := by
  funext α β key items build
  unfold group preparedGroups
  dsimp only
  split
  · rfl
  congr 1
  funext name
  have rows := groupRows_eq items (fun x => (key x,x)) name
  simp only [List.filterMap_map,Function.comp_def] at rows
  rw [←List.filterMap_eq_filter]
  unfold Option.guard
  rw [←rows,Std.HashMap.getD_eq_getD_getElem?,Associations.lookup_map]
  cases (groupRows items fun x => (key x,x))[name]? <;> rfl

end Vive.Analysis.NameIndex
