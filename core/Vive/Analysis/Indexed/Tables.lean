-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Std.Data.HashMap.Lemmas

namespace Vive.Analysis.Indexed

variable {κ α β : Type} [BEq κ] [Hashable κ]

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
    positions items key = Std.HashMap.ofList (items.map key).zipIdx := by
  unfold positions toMap
  congr 1
  generalize 0 = start
  induction items generalizing start <;> simp [*]
end Vive.Analysis.Indexed
