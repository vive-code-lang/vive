-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.Associations

namespace Vive.Analysis.Indexed

variable {κ α β : Type}

private theorem map_zipIdx (items : List α) (key : α → κ) :
    (items.zipIdx.map fun (x,i) => (key x,i)) = (items.map key).zipIdx := by
  generalize 0 = start
  induction items generalizing start <;> simp [*]

theorem lookup_zipIdx [BEq κ] [LawfulBEq κ] (xs : List κ) (i : Nat) (w : κ) :
    (xs.zipIdx i).lookup w = (xs.findIdx? (· == w)).map (i + ·) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.lookup,ih,List.findIdx?_cons]
    by_cases h : x = w
    · simp [h]
    · cases xs.findIdx? (· == w) <;> simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)] <;> omega

variable [BEq κ] [Hashable κ]

/-- Build the same table as ordered insertion without allocating index and entry lists. -/
abbrev toMap (items : List α) (entry : Nat → α → κ × β) :=
  Std.HashMap.ofList (items.zipIdx.map fun (x,i) => entry i x)

@[inline] private def insertAll (items : List α) (entry : Nat → α → κ × β) : Std.HashMap κ β :=
  foldl items {} fun table i x =>
    let (key,value) := entry i x
    table.insert key value

@[csimp] private theorem toMap_eq : @toMap = @insertAll := by
  funext κ α β eq hash items entry
  have build (xs : List (κ × β)) (m : Std.HashMap κ β) :
      m.insertMany xs = xs.foldl (fun t x => t.insert x.1 x.2) m := by
    induction xs generalizing m with
    | nil => simp
    | cons kv ks ih =>
      cases kv
      rw [Std.HashMap.insertMany_cons,ih,List.foldl_cons]
  change Std.HashMap.insertMany ∅ _ = _
  rw [build,List.foldl_map]
  rfl

/-- Associate each key with its last position, as in HashMap.ofList. -/
@[inline] def positions (items : List α) (key : α → κ) : Std.HashMap κ Nat :=
  toMap items fun i x => (key x,i)

theorem positions_eq (items : List α) (key : α → κ) :
    positions items key = Std.HashMap.ofList (items.map key).zipIdx :=
  congrArg Std.HashMap.ofList (map_zipIdx items key)

/-- Locate the first declaration of a key, even when other entries share its name. -/
@[inline] def firstPositions (items : List α) (key : α → κ) : Std.HashMap κ Nat :=
  foldl items (.emptyWithCapacity items.length) fun table i x => table.insertIfNew (key x) i

theorem firstPositions_eq [LawfulBEq κ] (items : List α) (key : α → κ) (k : κ) :
    (firstPositions items key)[k]? = items.findIdx? (fun x => key x == k) := by
  have indexed : firstPositions items key = Associations.table (items.map key).zipIdx := by
    rw [←map_zipIdx]
    simp [firstPositions,foldl,Associations.table,Associations.extend,Associations.indexBy,List.foldl_map]
  rw [indexed,Associations.lookup_table,lookup_zipIdx,List.findIdx?_map]
  simp [Function.comp_def]

end Vive.Analysis.Indexed
