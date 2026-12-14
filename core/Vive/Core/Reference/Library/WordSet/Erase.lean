-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Cells
import Vive.Core.Reference.Library.WordSet.Lookup
import Vive.Core.Reference.Library.WordSet.Directory.Operations

/-! Removal splices the matching index out of its bucket and
    prepends it to the free list. The payload and the links at
    all other residents retain their previous values. -/
namespace Vive.Core.Reference.Library.WordSet
variable {K : Type} [Key K] {t : Table K}

def Table.recycle (t : Table K) (bin : Nat) (prev : List Nat) (i : Nat) (rest : List Nat) : Table K :=
  ⟨t.forest.recycle (some bin) prev i rest,Cells.erase t.slots i⟩

theorem Table.Valid.recycle (h : t.Valid) (hit : t.path (some bin)=prev++i::rest) :
    (t.recycle bin prev i rest).Valid := by
  have live : i∈t.path (some bin) := hit.symm ▸ List.mem_append_right _ (.head _)
  have same := h.stored live
  refine ⟨h.fits,?_,((Cells.removed same).unique.mp h.unique).1,?_⟩
  · change (Cells.erase t.slots i).length ≤ t.cap
    rw [Cells.erase_size]; exact h.extent
  · change (t.forest.recycle _ _ _ _).Valid (placeAt t.cap (Cells.erase t.slots i))
    rw [Cells.place_erase (h.index live)]
    exact h.paths.recycle hit

variable [DecidableEq K]

def unlink (t : Table K) (w : K) (i : Nat) (rest : List Nat) : Table K :=
  t.recycle (bucket t.cap w) (locate t w).before i rest
def erase (t : Table K) (w : K) := match (locate t w).rest with
  | [] => t
  | i::tail => unlink t w i tail

@[simp] theorem cap_erase (t : Table K) (w) : (erase t w).cap=t.cap := by unfold erase; split <;> rfl
@[simp] theorem top_erase (t : Table K) (w) : (erase t w).top=t.top := by
  unfold erase; split
  · rfl
  · exact Cells.erase_size ..
theorem keep (t : Table K) (h : place? t w=none) : erase t w=t := by rw [erase,missing t h]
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
    rw [replaced e]
    exact h.recycle ((divided t w).trans (congrArg _ (tail_ e)))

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

def threaded (t : Table K) (w : K) (i : Nat) := t.dir.thread (point t w) i
theorem occupied (h : t.Valid) (p : place? t w=some i) : i<t.cap :=
  Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (hit h p)).choose h.extent
theorem inside (h : t.Valid) (p : place? t w=some i) : (point t w).backed t.cap :=
  address h (Nat.zero_lt_of_lt (occupied h p)) w
theorem directory (h : t.Valid) (p : place? t w=some i) :
    (erase t w).dir=(threaded t w i).set vacant (encode i) := by
  rw [replaced p]
  exact Forest.recycled (inside h p)
theorem returned (h : t.Valid) (p : place? t w=some i) : (erase t w).row=t.row.take i := by
  rw [replaced p]; exact Cells.image_erase (hit h p) _

end Vive.Core.Reference.Library.WordSet
