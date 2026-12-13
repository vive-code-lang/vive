-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Placement
import Vive.Core.Reference.State

/-! A word map denotes its occupied key/value pairs. The public lookup scans
    those pairs independently of the placement hash or probe order. The
    representation invariant relates that model to a sparse backing. -/
namespace Vive.Core.Reference.Library.WordMap

structure Pair where
  key : UInt64
  value : UInt64
  deriving DecidableEq, Repr

def wordValue (e : Pair) := Value.word e.value
def Pair.record (e : Pair) (read : Pair → Value := wordValue) : Value :=
  .record [.word (digest e.key),.word e.key,read e]

structure Table where
  cells : Array (Option Pair)

namespace Table
variable {t : Table}

def width (t : Table) := t.cells.size
def at? (t : Table) (i : Nat) := t.cells[i]?.join
def entries (t : Table) := t.cells.toList.filterMap id
def len (t : Table) := t.entries.length
def capacity (t : Table) := room t.width

def get (t : Table) (key : UInt64) : Option UInt64 :=
  (t.entries.find? (·.key == key)).map Pair.value

/-- Distinct keys index arbitrary resident values through `read`. The
    default representation holds the model's words directly. -/
def buckets (t : Table) (read : Pair → Value := wordValue) := t.cells.map (Option.map (·.record read))
def storage (t : Table) (read : Pair → Value := wordValue) : Value := .indexed t.len (t.buckets read)
def owner (t : Table) (read : Pair → Value := wordValue) : Value := .record [t.storage read,.word (mask t.width)]

theorem buckets_at (t : Table) (i : Nat) (read : Pair → Value := wordValue) :
    (t.buckets read)[i]?.join = (t.at? i).map (·.record read) := by
  rw [buckets,Array.getElem?_map,at?]
  cases t.cells[i]? <;> rfl

@[simp] theorem buckets_size (t : Table) (read : Pair → Value := wordValue) :
    (t.buckets read).size = t.width := Array.size_map ..

theorem len_le (t : Table) : t.len ≤ t.width := by
  simpa [len,entries,width] using List.length_filterMap_le id t.cells.toList

def dist (t : Table) (k : UInt64) (i : Nat) := distance t.width (home t.width k) i
def pos (t : Table) (k : UInt64) (d : Nat) := after t.width (home t.width k) d

theorem inside (hit : t.at? i = some x) : i < t.width := by
  exact (Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp hit)).choose

theorem member (t : Table) (x : Pair) : x ∈ t.entries ↔ ∃ i, t.at? i = some x := by
  rw [entries,List.mem_filterMap]
  simp only [id_eq,exists_eq_right,List.mem_iff_getElem?,
    Array.getElem?_toList,at?,Option.join_eq_some]

def Unique (t : Table) := ∀ i j k v w,
  t.at? i = some ⟨k,v⟩ → t.at? j = some ⟨k,w⟩ → i = j

/-- Each resident is reachable from its home without crossing a vacancy. -/
def Reachable (t : Table) := ∀ i x, t.at? i = some x → ∀ j < t.width,
  t.dist x.key j < t.dist x.key i → t.at? j ≠ none

structure Valid (t : Table) : Prop where
  layout : Layout t.width
  load : t.len ≤ t.capacity
  unique : t.Unique
  reachable : t.Reachable

theorem missing (t : Table) (k : UInt64) :
    t.get k = none ↔ ∀ i v, t.at? i ≠ some ⟨k,v⟩ := by
  simp only [get,Option.map_eq_none',List.find?_eq_none,beq_iff_eq,member]
  constructor
  · exact fun h i v e => h ⟨k,v⟩ ⟨i,e⟩ rfl
  · rintro h ⟨a,v⟩ ⟨i,hit⟩ rfl
    exact h i v hit

theorem present (h : t.get k = some v) : ∃ i, t.at? i = some ⟨k,v⟩ := by
  obtain ⟨⟨a,b⟩,found,rfl⟩ := Option.map_eq_some'.mp h
  have eq := List.find?_some found
  have kEq : a = k := eq_of_beq eq
  cases kEq
  exact (member ..).mp (List.mem_of_find?_eq_some found)

theorem stored (unique : t.Unique) (h : t.at? i = some ⟨k,v⟩) : t.get k = some v := by
  cases e : t.get k with
  | none => exact ((t.missing k).mp e i v h).elim
  | some w =>
    obtain ⟨j,hit⟩ := present e
    cases unique i j k v w h hit
    cases h.symm.trans hit
    rfl

theorem Unique.lookup (u : t.Unique) : t.get k = some v ↔ ∃ i, t.at? i = some ⟨k,v⟩ :=
  ⟨present,fun ⟨_,hit⟩ => stored u hit⟩

private theorem list_hole (l : List (Option Pair)) (h : (l.filterMap id).length < l.length) : none ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | none => exact .head xs
    | some y => exact .tail _ (ih (by simpa using h))

theorem Valid.vacancy (v : t.Valid) (nz : t.width ≠ 0) : ∃ i < t.width, t.at? i = none := by
  have bound := Nat.lt_of_le_of_lt v.load (v.layout.spare nz)
  have hole := list_hole t.cells.toList (by simpa [len,entries,width] using bound)
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp hole
  rw [Array.getElem?_toList] at e
  exact ⟨i,(Array.getElem?_eq_some_iff.mp e).choose,by rw [at?,e]; rfl⟩
end Table


theorem Pair.trivial (x : Pair) (m : Memory) : release x.record m = m := by
  simp [record,wordValue,release]

def Table.disposed (t : Table) (m : Memory) := {m with held := m.held - t.width}

theorem Table.release_storage (t : Table) (m : Memory) : release t.storage m = t.disposed m := by
  let f := fun (cell : Option Value) (m : Memory) => match _selected : cell with
    | none => m
    | some v => release v m
  have inert (xs : List (Option Pair)) (m : Memory) : ((xs.map (Option.map Pair.record)).foldr f m) = m := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.foldr_cons,ih]
      cases p with
      | none => rfl
      | some x => exact x.trivial m
  rw [storage,release]
  change t.buckets.foldr f {m with held := m.held - t.buckets.size} = _
  rw [←Array.foldr_toList,buckets_size,buckets,Array.toList_map,inert]
  rfl

theorem Table.release_owner (t : Table) (m : Memory) : release t.owner m = t.disposed m := by
  simp [owner,release,release_storage]

end Vive.Core.Reference.Library.WordMap
