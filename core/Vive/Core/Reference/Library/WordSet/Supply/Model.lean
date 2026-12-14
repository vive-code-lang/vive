-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Erase

/-! Insertions use the first reusable index or extend the high
    water mark. In the current table an absent key follows the
    terminal link. A rebuilt table prepends a new head. -/
namespace Vive.Core.Reference.Library.WordSet.Supply
variable {K : Type} [Key K]

def available (t : Table K) := t.holes≠[] ∨ t.top<t.cap
def index (t : Table K) := t.holes.head?.getD t.top
def base (t : Table K) := match t.holes with
  | [] => t.forest
  | i::tail => t.forest.remove none [] i tail
def pre (t : Table K) (k : K) (front : Bool) := if front then [] else t.chain k
def rest (t : Table K) (k : K) (front : Bool) := if front then t.chain k else []
def address (t : Table K) (k : K) (front : Bool) := pred (home t.cap k) (pre t k front)
def table (t : Table K) (k : K) (front : Bool) : Table K :=
  let i := index t
  ⟨(base t).insert (some (bucket t.cap k)) (pre t k front) i (rest t k front),t.slots.put i k⟩
def successor (t : Table K) := (base t).dir.links vacant
def value (t : Table K) (k : K) (front : Bool) := t.links (address t k front)

variable {t : Table K} {k : K} {front : Bool}
theorem halves (t : Table K) (k front) : t.chain k = pre t k front ++ rest t k front := by cases front <;> simp [pre,rest]
theorem append [DecidableEq K] (t : Table K) (miss : place? t k=none) : address t k false=point t k := by
  change pred (home t.cap k) (t.chain k)=_; rw [divided,missing t miss,List.append_nil]; rfl
theorem terminal (h : t.Valid) : value t k false=0 := by
  have w : Walk t.links (address t k false) [] := h.paths.routed (halves t k false)
  exact w.head
theorem fresh (t : Table K) (z : t.holes=[]) : index t=t.top := by simp [index,z]
theorem hole (t : Table K) (nz : t.holes≠[]) : index t ∈ t.holes := by
  unfold index; cases e : t.holes <;> first | contradiction | exact .head _
theorem spare (h : t.Valid) : Cells.spare t.slots (index t) := by
  by_cases z : t.holes=[]
  · exact .inr (fresh t z)
  · exact .inl (h.hole.mp (hole t z))
theorem inside (h : t.Valid) (room : available t) : index t < t.cap := by
  by_cases z : t.holes=[]
  · rw [fresh t z]; exact room.resolve_left (fun e => e z)
  · exact Nat.lt_of_lt_of_le (h.index (hole t z)) h.extent
theorem pos (h : t.Valid) (room : available t) : (address t k front).backed t.cap :=
  h.addr (Nat.zero_lt_of_lt (inside h room)) (fun _ m => (halves t k front).symm ▸ List.mem_append_left _ m)
theorem old (h : t.Valid) : t.row.cell (index t)=none := by
  change t.slots[index t]?.join=none
  rcases spare h with e | e
  · rw [e]; rfl
  · simp [e,getElem?_neg t.slots t.slots.length (Nat.lt_irrefl _)]
theorem added (h : t.Valid) : Added t.items (table t k front).items k := Cells.added (spare h) _
theorem top (h : t.Valid) : (table t k front).top = if t.holes=[] then t.top+1 else t.top := by
  change (t.slots.put _ k).length=_
  rw [Cells.put_size]
  by_cases z : t.holes=[]
  · simp [z,fresh t z,Table.top]
  · have lt : index t<t.slots.length := h.index (hole t z)
    simp [z,Nat.ne_of_lt lt,Table.top]
@[simp] theorem base_cap (t : Table K) : (base t).dir.cap=t.cap := by unfold base; split <;> rfl
@[simp] theorem cap (t : Table K) (k front) : (table t k front).cap=t.cap := base_cap t
@[simp] theorem base_bytes (t : Table K) : (base t).dir.owner=t.dir.owner := by
  unfold base; split
  · rfl
  · exact Directory.free ..
theorem preserves (t : Table K) (p) (h : p≠vacant) : (base t).dir.links p=t.links p := by
  unfold base; split
  · rfl
  · exact other _ h _
theorem suffix (t : Table K) : (base t).path none=t.holes.tail := by
  unfold base; cases e : t.holes
  · exact e
  · rfl
theorem bucket (t : Table K) (b) : (base t).path (some b)=t.path (some b) := by unfold base; split <;> rfl
theorem holes (t : Table K) (k front) : (table t k front).holes=t.holes.tail := suffix t
theorem target (h : t.Valid) : (table t k front).row=t.row.put (index t) k := by
  unfold Table.row; rw [cap]; exact Cells.image_put (spare h) _ _
theorem held (h : t.Valid) : t.links vacant=WordSet.first t.holes := (h.paths.walk none).head
theorem free_nil (h : t.Valid) (z : t.holes=[]) : t.links vacant=0 := by rw [held h,z]; rfl
theorem free_some (h : t.Valid) (nz : t.holes≠[]) : t.links vacant=encode (index t) := by
  rw [held h,index]; cases e : t.holes <;> first | contradiction | rfl
theorem next (t : Table K) (nz : t.holes≠[]) : successor t=t.links (.link (index t)) := by
  unfold successor base index
  cases e : t.holes <;> first | contradiction | rfl

private theorem detached (h : t.Valid) : (base t).Valid (place (placeAt t.cap t.slots) (index t) none) := by
  unfold base index
  cases e : t.holes with
  | nil =>
    have z : place (placeAt t.cap t.slots) t.top none = placeAt t.cap t.slots := by
      funext i
      by_cases eq : i=t.top
      · subst i; simp [place,placeAt,Table.top,getElem?_neg t.slots t.slots.length (Nat.lt_irrefl _)]
      · simp [place,eq]
    change t.forest.Valid (place (placeAt t.cap t.slots) t.top none); rw [z]; exact h.paths
  | cons i is => exact h.paths.remove (a:=[]) e

theorem valid (h : t.Valid) (room : available t) (no : k∉t.items) : (table t k front).Valid := by
  refine ⟨by rw [cap]; exact h.fits,?_,(added h).unique.mpr ⟨h.unique,no⟩,?_⟩
  · rw [top h,cap]; split
    · rename_i z; exact room.resolve_left (fun e => e z)
    · exact h.extent
  · have found : (base t).path (some (WordSet.bucket t.cap k))=pre t k front ++ rest t k front :=
      (bucket t _).trans (halves t k front)
    have no : place (placeAt t.cap t.slots) (index t) none (index t) = none := if_pos rfl
    have ins := (detached h).insert found no
    rw [twice] at ins
    rw [cap,show (table t k front).slots=t.slots.put (index t) k from rfl,Cells.place_put (spare h)]
    exact ins

end Vive.Core.Reference.Library.WordSet.Supply
