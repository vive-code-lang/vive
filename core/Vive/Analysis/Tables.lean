-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace Vive.Analysis

variable {κ : Type u} {α : Type v} {β : Type w} [BEq κ] [Hashable κ]

theorem insertMany_foldl (xs : List (κ × β)) (m : Std.HashMap κ β) :
    m.insertMany xs = xs.foldl (fun t x => t.insert x.1 x.2) m := by
  induction xs generalizing m with
  | nil => simp
  | cons kv ks ih =>
    cases kv
    rw [Std.HashMap.insertMany_cons,ih,List.foldl_cons]

/-- Insert entries in array order without allocating a list. Later entries replace earlier ones. -/
abbrev toMapArray (items : Array α) (entry : α → κ × β) :=
  Std.HashMap.ofList (items.toList.map entry)

@[inline] private def insertAll (items : Array α) (entry : α → κ × β) : Std.HashMap κ β :=
  items.foldl (fun table x =>
    let (key,value) := entry x
    table.insert key value) {}

@[csimp] private theorem toMapArray_eq : @toMapArray = @insertAll := by
  funext κ α β eq hash items entry
  change Std.HashMap.insertMany ∅ _ = _
  rw [insertMany_foldl,List.foldl_map,Array.foldl_toList]
  rfl

end Vive.Analysis
