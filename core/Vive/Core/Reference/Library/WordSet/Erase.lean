-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Cells
import Vive.Core.Reference.Library.WordSet.Lookup
import Vive.Core.Reference.Library.WordSet.Directory.Operations

/-! Removal splices the matching index out of its bucket and
    prepends it to the free list. The payload and the links at
    all other residents retain their previous values. -/
namespace Vive.Core.Reference.Library.WordSet

def unlink (t : Table) (w : UInt64) (i : Nat) (rest : List Nat) : Table :=
  let f := t.forest.remove (some (bucket t.cap w)) (locate t w).before i rest
  ⟨f.insert none [] i (f.path none),t.slots.erase i⟩
def erase (t : Table) (w : UInt64) := match (locate t w).rest with
  | [] => t
  | i::tail => unlink t w i tail

@[simp] theorem cap_erase (t : Table) (w) : (erase t w).cap=t.cap := by unfold erase; split <;> rfl
@[simp] theorem top_erase (t : Table) (w) : (erase t w).top=t.top := by
  unfold erase; split
  · rfl
  · exact Cells.erase_size ..
theorem keep (t : Table) (h : place? t w=none) : erase t w=t := by rw [erase,missing t h]
theorem tail_ (h : place? t w=some i) : (locate t w).rest=i::(locate t w).rest.tail := by
  unfold place? found at h
  cases e : (locate t w).rest <;> simp_all

theorem replaced (h : place? t w=some i) : erase t w=unlink t w i (locate t w).rest.tail := by
  unfold erase; rw [tail_ h]; rfl
theorem removed (h : t.Valid) (p : place? t w=some i) : Added (erase t w).items t.items w := by
  rw [replaced p]; exact Cells.removed (hit h p)

theorem erased (h : t.Valid) (w) : (erase t w).Valid := by
  cases e : place? t w with
  | none => rw [keep _ e]; exact h
  | some i =>
    have same := hit h e
    have lt := (List.getElem?_eq_some_iff.mp same).choose
    refine ⟨by rw [cap_erase]; exact h.fits,by rw [top_erase,cap_erase]; exact h.extent,
      ((removed h e).unique.mp h.unique).1,?_⟩
    let o := placeAt t.cap t.slots
    have a : t.chain w=(locate t w).before++i::(locate t w).rest.tail := (divided t w).trans (congrArg _ (tail_ e))
    have del := h.paths.remove a
    have fresh : place o i none i=none := if_pos rfl
    have add := del.insert (r := none) (a := []) rfl fresh
    rw [twice] at add
    rw [cap_erase,replaced e,show (unlink t w i _).slots=Cells.erase t.slots i from rfl,Cells.place_erase lt]
    exact add

theorem erased_members (h : t.Valid) (w k) : k∈(erase t w).items ↔ k∈t.items ∧ k≠w := by
  cases e : place? t w with
  | none =>
    have no : w ∉ t.items := by simpa [Table.contains,e] using (member h w).symm
    rw [keep _ e]
    exact ⟨fun a => ⟨a,fun m => no (m ▸ a)⟩,And.left⟩
  | some i =>
    have rm := removed h e
    have no := (rm.unique.mp h.unique).2
    rw [rm.mem]
    exact ⟨fun a => ⟨.inr a,fun m => no (m ▸ a)⟩,fun h => h.1.resolve_left h.2⟩

def unthread (t : Table) (w : UInt64) (i : Nat) := t.dir.set (point t w) (t.links (.link i))
def threaded (t : Table) (w : UInt64) (i : Nat) := (unthread t w i).set (.link i) (t.links vacant)
theorem occupied (h : t.Valid) (p : place? t w=some i) : i<t.cap :=
  Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (hit h p)).choose h.extent
theorem inside (h : t.Valid) (p : place? t w=some i) : (point t w).backed t.cap :=
  address h (Nat.zero_lt_of_lt (occupied h p)) w
theorem distinct (q : Addr) (h : q.backed cap) : vacant ≠ q := fun e => by cases e; contradiction
theorem unchanged (h : t.Valid) (p : place? t w=some i) : (unthread t w i).links vacant=t.links vacant :=
  other _ (distinct _ (inside h p)) _
theorem directory (h : t.Valid) (p : place? t w=some i) :
    (erase t w).dir=(threaded t w i).set vacant (encode i) := by
  rw [replaced p]
  change ((unthread t w i).set (.link i) ((unthread t w i).links vacant)).set vacant (encode i) = _
  rw [unchanged h p]; rfl
theorem returned (h : t.Valid) (p : place? t w=some i) : (erase t w).row=t.row.take i := by
  rw [replaced p]; exact Cells.image_erase (hit h p) _

end Vive.Core.Reference.Library.WordSet
