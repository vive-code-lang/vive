-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Slot

/-! An ordered series of replacements revises exactly the selected
    nodes. When it visits each handle once, the final sequence
    equals the pointwise map of the chosen replacement function. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
variable {batch xs all : List Node} {n : Node}
abbrev Replacement := Node → Value
def replaceOne (f : Replacement) (n : Node) := n.set (f n)
def replaceAt (f : Replacement) (seen : List Node) (orig : Node) :=
  seen.foldl (fun acc n => patch n.id (f n) acc) orig
def modifiedItems (f : Replacement) (seen items : List Node) := items.map (replaceAt f seen)
@[simp] theorem patch_self (v : Value) (n : Node) : patch n.id v n=n.set v := by simp [patch]
theorem unseen (f : Replacement) (h : n.id ∉ batch.map Node.id) : replaceAt f batch n=n := by
  induction batch with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [replaceAt,List.foldl_cons,patch,if_neg h.1]; exact ih h.2
theorem seen (f : Replacement) (member : n ∈ xs) (unique : (xs.map Node.id).Nodup) : replaceAt f xs n=replaceOne f n := by
  induction xs with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    rw [replaceAt,List.foldl_cons]
    cases List.mem_cons.mp member with
    | inl same =>
      subst k
      rw [patch_self]
      exact unseen f (n:=n.set (f n)) fresh
    | inr in_ =>
      have diff : n.id≠k.id := by intro e; exact fresh (e ▸ List.mem_map.mpr ⟨n,in_,rfl⟩)
      rw [patch,if_neg diff]; exact ih in_ distinct
@[simp] theorem modified_nil (f : Replacement) (xs) : modifiedItems f [] xs=xs := by
  unfold modifiedItems
  have h : replaceAt f []=id := rfl
  rw [h,List.map_id]
theorem replacements_cons (f : Replacement) (x xs all) :
    modifiedItems f xs (patched all x.id (f x))=modifiedItems f (x::xs) all := by
  simp only [modifiedItems,patched,List.map_map]; rfl
theorem mapped (f : Replacement) (h : xs.Perm all) (uniq : (all.map Node.id).Nodup) :
    modifiedItems f xs all=all.map (replaceOne f) :=
  List.map_congr_left (fun _ m => seen f (h.mem_iff.mpr m) ((h.map Node.id).nodup_iff.mpr uniq))
end Linked

end Vive.Core.Reference.Library.Collection
