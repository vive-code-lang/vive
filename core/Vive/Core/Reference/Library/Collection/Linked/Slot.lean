-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Chain
import Vive.Core.Reference.Library.Sparse.Occupancy

/-! Removing or replacing a resident changes exactly its physical
    slot. A replacement preserves all link identities and the
    representation of every linked segment. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
variable {a : Arena} {x n : Node} {xs : List Node}
def Resident (a : Arena) (x : Node) := a.cell x.id=some x.item
theorem positive (h : Resident a x) : x.id≠0 := by intro bad; simp [Resident,Arena.cell,bad] at h
theorem occupied (h : Resident a x) : a.rows[slot x.id]?=some (some x.item) := by
  have nz := positive h
  exact Sparse.Occupancy.inside (by simpa [Resident,Arena.cell,nz] using h)
theorem inBounds (h : Resident a x) : slot x.id<a.rows.size := (Array.getElem?_eq_some_iff.mp (occupied h)).1
theorem injective (nz : h≠0) (q : k≠0) : slot h = slot k ↔ h=k := by
  have a : h.toNat ≠ 0 := fun z => nz (UInt64.toNat_inj.mp z)
  have b : k.toNat ≠ 0 := fun z => q (UInt64.toNat_inj.mp z)
  rw [←UInt64.toNat_inj]; unfold slot; omega
def Arena.set (a : Arena) (h : Link) (v : Option Value) := {a with rows:=a.rows.set! (slot h) v}
def Arena.erase (a : Arena) (x : Node) := a.set x.id none
def Arena.fill (a : Arena) (x : Node) (v : Value) := a.set x.id (some v)
@[simp] theorem same (h : Resident a n) : a.fill n n.item=a := by
  unfold Arena.fill Arena.set; rw [Sparse.Occupancy.self (occupied h)]
theorem removed (h : Resident a x) : (a.erase x).count+1=a.count := Sparse.Occupancy.remove (occupied h)
theorem empty_ (h : Resident a x) : (a.erase x).rows[slot x.id]?=some none := by
  simp [Arena.erase,Arena.set,inBounds h]
theorem kept (h : Resident a x) (v : Value) : (a.fill x v).count=a.count := Sparse.Occupancy.replace (occupied h) v
@[simp] theorem restore (a : Arena) (x : Node) (v : Value) : (a.erase x).fill x v=a.fill x v := by
  simp [Arena.set,Arena.fill,Arena.erase,Array.setIfInBounds_setIfInBounds]
theorem isolated (a : Arena) (x y : Link) (nz : x≠0) (different : x≠y) (v : Option Value) :
    (a.set x v).cell y=a.cell y := by
  by_cases z : y=0
  · simp [Arena.cell,z]
  · have diff : slot x ≠ slot y := fun e => different ((injective nz z).mp e)
    simp [Arena.set,Arena.cell,z,diff]
theorem replaced (h : Resident a x) (v : Value) : (a.fill x v).cell x.id=some v := by
  simp [Arena.cell,Arena.set,Arena.fill,positive h,inBounds h]

def Node.set (n : Node) (v : Value) := {n with item:=v}
def patch (x : Link) (v : Value) (n : Node) := if n.id=x then n.set v else n
def patched (xs : List Node) (x : Link) (v : Value) := xs.map (patch x v)
@[simp] theorem tag (n) (x : Link) (v : Value) : (patch x v n).id=n.id := by unfold patch; split <;> rfl
@[simp] theorem heads (xs) (v) (x) (d) : first (patched xs x v) d=first xs d := by cases xs <;> simp [patched,first]
@[simp] theorem tails (xs) (v) (x) (d) : last (patched xs x v) d=last xs d := by
  unfold last patched; rw [←List.map_reverse]; exact heads ..
@[simp] theorem labels (xs) (v) (x) : (patched xs x v).map Node.id=xs.map Node.id := by
  simp [patched,List.map_map,Function.comp_def]
@[simp] theorem patch_length (xs) (v) (x) : (patched xs x v).length=xs.length := by simp [patched]
theorem skip {x : Link} (h : x ∉ xs.map Node.id) (v : Value) : patched xs x v=xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    change patch x v n :: patched ns x v = _
    rw [ih h.2,patch,if_neg (Ne.symm h.1)]
private theorem updated (h : Resident a x) (node : a.At p n q) (v) :
    (a.fill x v).At p (patch x.id v n) q := by
  by_cases eq : n.id=x.id
  · rw [patch,if_pos eq]
    exact ⟨node.valid,by change _ = some v; rw [show (n.set v).id=x.id from eq,replaced h],node.before,node.after⟩
  · rw [patch,if_neg eq]
    exact ⟨node.valid,by rw [Arena.fill,isolated _ _ _ (positive h) (Ne.symm eq),node.item],node.before,node.after⟩
theorem modified (h : Resident a x) (chain : a.chain p xs q) (v) :
    (a.fill x v).chain p (patched xs x.id v) q := by
  induction xs generalizing p with
  | nil => exact True.intro
  | cons n ns ih =>
    change (a.fill x v).At p (patch _ _ n) (first (patched ns x.id v) q) ∧
      (a.fill x v).chain (patch _ _ n).id (patched ns x.id v) q
    rw [heads,tag]; exact ⟨updated h chain.1 v,ih chain.2⟩
theorem preserved (h : Resident a x) (origin : a.Represents xs) (v : Value) :
    (a.fill x v).Represents (patched xs x.id v) := by
  exact ⟨by rw [heads]; exact origin.front,by rw [tails]; exact origin.back,
    by rw [labels]; exact origin.distinct,modified h origin.chain v,
    by rw [kept h,patch_length,origin.count],by rw [patch_length]; exact origin.bounded⟩
theorem unvisited (h : Resident a n) (away : n.id ∉ xs.map Node.id) (origin : Iter.Covers a xs token) (v : Value) :
    Iter.Covers (a.fill n v) xs token := by
  obtain ⟨⟨p,q,c⟩,one,two,count⟩ := origin
  have change_ := modified h c v
  rw [skip away] at change_
  exact ⟨⟨p,q,change_⟩,one,two,count⟩
end Linked

end Vive.Core.Reference.Library.Collection
