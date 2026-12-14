-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Forest
import Vive.Core.Reference.Library.WordDeque.Image.Update
import Vive.Core.Reference.Library.WordDeque.Metrics

/-! The logical set is the distinct resident keys in physical
    order. Before the high water mark, each index belongs to the
    chain of its key or the free list. Unused metadata can retain
    arbitrary links. -/
namespace Vive.Core.Reference.Library.WordSet

open WordDeque (Image)
abbrev Cells (K : Type := UInt64) := List (Option K)
variable {K : Type} [Key K]
def values (s : Cells K) := s.filterMap id
def image (s : Cells K) (cap : Nat) : Image K := ⟨cap,(values s).length,fun i => s[i]?.join⟩
def placeAt (c : Nat) (s : Cells K) : Location := fun i => s[i]?.map (Option.map (bucket c))
omit [Key K] in
theorem resident (s : Cells K) : w∈values s ↔ ∃ i : Nat, s[i]? = some (some w) := by
  simp only [values,List.mem_filterMap,id_eq]
  constructor
  · rintro ⟨_,h,rfl⟩; obtain ⟨i,lt,e⟩ := List.getElem_of_mem h
    exact ⟨i,by rw [getElem?_pos s i lt,e]⟩
  · rintro ⟨i,h⟩; exact ⟨some w,List.mem_of_getElem? h,rfl⟩
private theorem length_le [BEq α] [LawfulBEq α] (xs ys : List α) (h : xs.Nodup) (s : xs⊆ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons i is ih =>
    have n := s (.head _)
    have keep : is ⊆ ys.erase i := by
      intro j mem
      have ne : j ≠ i := fun e => (List.nodup_cons.mp h).1 (e ▸ mem)
      exact (List.mem_erase_of_ne ne).mpr (s (.tail _ mem))
    have lt := ih _ (List.nodup_cons.mp h).2 keep
    have pos := List.length_pos_of_mem n
    rw [List.length_erase_of_mem n] at lt
    simp only [List.length_cons]; omega

structure Table (K : Type := UInt64) [Key K] where
  forest : Forest
  slots : Cells K
namespace Table
abbrev dir (t : Table K) := t.forest.dir
abbrev cap (t : Table K) := t.dir.cap
abbrev path (t : Table K) := t.forest.path
abbrev links (t : Table K) := t.dir.links
def top (t : Table K) := t.slots.length
def items (t : Table K) := values t.slots
def len (t : Table K) := t.items.length
def row (t : Table K) := image t.slots t.cap
def get (t : Table K) (i : Nat) := (t.row.cell i).getD default
def contains [DecidableEq K] (t : Table K) (w : K) := decide (w ∈ t.items)
def holes (t : Table K) := t.path none
def chain (t : Table K) (w : K) := t.path (some (bucket t.cap w))
def owner (t : Table K) := Value.record [t.row.storage,t.dir.owner,.word (mask t.cap),.word t.top.toUInt64,.word (t.links vacant)]
def blank (c id : Nat) : Table K := ⟨Forest.blank c id,[]⟩

structure Valid (t : Table K) : Prop where
  fits : t.cap ≤ limit
  extent : t.top ≤ t.cap
  unique : t.items.Nodup
  paths : t.forest.Valid (placeAt t.cap t.slots)
variable {t : Table K}
theorem initial (h : c≤limit) (id) : (blank (K:=K) c id).Valid :=
  ⟨h,Nat.zero_le _,List.nodup_nil,by
    have e : placeAt (K:=K) c [] = (fun _ => none) := by funext j; simp [placeAt]
    change (Forest.blank c id).Valid (placeAt (K:=K) c []); rw [e]; exact Forest.initial ..⟩
theorem length (t : Table K) : t.len ≤ t.top := List.length_filterMap_le ..
theorem Valid.inside (h : t.Valid) : t.len ≤ t.cap := Nat.le_trans t.length h.extent
theorem Valid.subsetSize [DecidableEq K] (h : t.Valid) {u : Table K} (sub : t.items ⊆ u.items) : t.len ≤ u.len :=
  length_le _ _ h.unique sub
theorem Valid.index (h : t.Valid) (a : i∈t.path r) : i<t.top := by
  have k := (h.paths.mem r i).mp a
  apply Classical.byContradiction
  intro o
  have e : t.slots[i]?=none := getElem?_neg _ _ o
  simp [placeAt,e] at k
theorem Valid.steps (h : t.Valid) (r) : (t.path r).length ≤ t.top := by
  have sub : t.path r ⊆ List.range t.top := fun _ m => List.mem_range.mpr (h.index m)
  simpa using length_le _ _ (h.paths.unique r) sub
theorem Valid.hole (h : t.Valid) : i∈t.holes ↔ t.slots[i]? = some none := by
  change i∈t.forest.path none ↔ _; rw [h.paths.mem,placeAt]
  cases t.slots[i]? with
  | none => simp
  | some w => cases w <;> simp
theorem Valid.stored (h : t.Valid) (k : i∈t.path (some b)) : t.slots[i]? = some (some (t.get i)) := by
  obtain q := (h.paths.mem _ _).mp k
  simp only [placeAt] at q
  simp only [get,row,image]
  cases e : t.slots[i]? with
  | none => simp [e] at q
  | some w => cases w with
    | none => simp [e] at q
    | some w => rfl
theorem Valid.cell (h : t.Valid) (k : i∈t.chain w) : t.row.cell i = some (t.get i) := by
  change t.slots[i]?.join = _; rw [h.stored k]; rfl
theorem Valid.located (h : t.Valid) (e : t.slots[i]? = some (some w)) : i∈t.chain w ∧ t.get i=w := by
  refine ⟨(h.paths.mem ..).mpr ?_,?_⟩
  · simp [placeAt,e]
  · simp [get,row,image,e]
theorem Valid.reachable (h : t.Valid) : w∈t.items ↔ ∃ i∈t.chain w, t.get i=w := by
  rw [items,resident]
  constructor
  · rintro ⟨i,e⟩; exact ⟨i,h.located e⟩
  · rintro ⟨i,k,e⟩; exact ⟨i,(h.stored k).trans (by rw [e])⟩
theorem Valid.addr (h : t.Valid) (cap : 0<t.cap) (pre : xs ⊆ t.chain w) :
    (pred (home t.cap w) xs).backed t.cap := by
  rcases pred_address (home t.cap w) xs with a | ⟨i,k,a⟩
  · rw [a]; exact bucket_lt h.fits cap w
  · rw [a]; exact Nat.lt_of_lt_of_le (h.index (pre k)) h.extent
def dispose (t : Table) (m : Memory) := {m with held := m.held - 4*t.cap, released := m.released.push t.dir.id}
theorem released (t : Table) (m : Memory) : release t.owner m = t.dispose m := by
  simp only [owner,release,List.foldr_cons,List.foldr_nil,Directory.owner,Directory.size,Image.release]
  have k : m.held-words t.cap-t.row.cap=m.held-4*t.cap := by
    change m.held-words t.cap-t.cap=_
    unfold words dirs; omega
  rw [k]; rfl
end Table

end Vive.Core.Reference.Library.WordSet
