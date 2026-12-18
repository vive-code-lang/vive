-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Std.Data.TreeMap.AdditionalOperations

namespace Vive.Analysis

open Std.DTreeMap.Internal (Impl) in
theorem lookup_map [Ord κ] [Std.LawfulEqOrd κ]
    (row : Std.TreeMap κ α) (f : κ → α → β) (i : κ) :
    (row.map f)[i]? = row[i]?.map (f i) := by
  obtain ⟨⟨t,h⟩⟩ := row
  change Impl.Const.get? (t.map f) i = (Impl.Const.get? t i).map (f i)
  clear h
  induction t with
  | leaf => rfl
  | inner _ k v l r il ir =>
    simp only [Impl.map,Impl.Const.get?]
    cases h : compare i k <;> simp [il,ir]
    cases Std.LawfulEqCmp.eq_of_compare h; rfl

variable {κ : Type u} {α : Type v} {β : Type w} [BEq κ] [Hashable κ]

theorem insertMany_foldl (xs : List (κ × β)) (m : Std.HashMap κ β) :
    m.insertMany xs = xs.foldl (fun t x => t.insert x.1 x.2) m := by
  induction xs generalizing m with
  | nil => simp
  | cons kv ks ih =>
    cases kv
    rw [Std.HashMap.insertMany_cons,ih,List.foldl_cons]

@[inline] private def insertEntry (table : Std.HashMap κ β) (entry : κ × β) :=
  table.insert entry.1 entry.2

/-- Insert projected entries in order. Later entries replace earlier ones. -/
abbrev toMap (items : List α) (entry : α → κ × β) :=
  Std.HashMap.ofList (items.map entry)

@[inline] private def insertList (items : List α) (entry : α → κ × β) : Std.HashMap κ β :=
  items.foldl (fun table x => insertEntry table (entry x)) {}

@[csimp] private theorem toMap_eq : @toMap = @insertList := by
  funext κ α β eq hash items entry
  change Std.HashMap.insertMany ∅ _ = _
  rw [insertMany_foldl,List.foldl_map]
  rfl

/-- Insert entries in array order without allocating a list. -/
abbrev toMapArray (items : Array α) (entry : α → κ × β) :=
  Std.HashMap.ofList (items.toList.map entry)

@[inline] private def insertArray (items : Array α) (entry : α → κ × β) : Std.HashMap κ β :=
  items.foldl (fun table x => insertEntry table (entry x)) {}

@[csimp] private theorem toMapArray_eq : @toMapArray = @insertArray := by
  funext κ α β eq hash items entry
  change toMap items.toList entry = _
  rw [toMap_eq,insertList,Array.foldl_toList]
  rfl

@[inline] def prependRow (m : Std.HashMap κ (List β)) (kv : κ × β) :=
  m.alter kv.1 fun vs => some (kv.2 :: vs.getD [])

/-- Retain every projected entry in source order, including duplicates. -/
@[inline] def groupRows (rows : List α) (entry : α → κ × β) : Std.HashMap κ (List β) :=
  rows.foldr (fun x m => prependRow m (entry x)) {}

theorem groupRows_eq [LawfulBEq κ] (rows : List α) (entry : α → κ × β) (k : κ) :
    (groupRows rows entry)[k]?.getD [] =
      (rows.map entry).filterMap fun x => if x.1 == k then some x.2 else none := by
  induction rows with
  | nil => simp [groupRows]
  | cons x rest ih =>
    rw [groupRows,List.foldr_cons,←groupRows,List.map_cons,List.filterMap_cons]
    by_cases e : (entry x).1 = k <;> simp [prependRow,Std.HashMap.getElem?_alter,e,ih]

theorem groupRows_mem [LawfulBEq κ] (rows : List α) (entry : α → κ × β) (k : κ) (v : β) :
    v ∈ (groupRows rows entry)[k]?.getD [] ↔ (k,v) ∈ rows.map entry := by
  rw [groupRows_eq]
  generalize rows.map entry = es
  simp [List.mem_filterMap,Prod.exists]

end Vive.Analysis
