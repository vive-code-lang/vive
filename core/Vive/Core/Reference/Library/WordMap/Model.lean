-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapProbe.Search
import Vive.Core.Reference.Library.WordMap.Placement
import Vive.Core.Reference.State

/-! A map denotes its occupied key/value pairs. The public lookup scans
    those pairs independently of the placement hash or probe order. The
    representation invariant relates that model to a sparse backing. -/
namespace Vive.Core.Reference.Library.WordMap

/-- Physical encoding and home bucket of a resident key. The choice
    of query equality is independent of this representation. -/
class KeyForm (K : Type) where
  hash : K → UInt64
  stored : K → Value
  home : Nat → K → Nat
  empty_fit : ∀ key, home 0 key<2^64
  inside : ∀ {n} (key : K), 0<n → home n key<n

instance : KeyForm UInt64 := ⟨digest,Value.word,home,by simp,home_lt⟩

@[simp] theorem word_home (n : Nat) (k : UInt64) : KeyForm.home n k=home n k := rfl

/-- A word value also indexes an arbitrary payload through `read`.
    Complete keys carry the resident identity as well as its contents. -/
structure Pair (K : Type := UInt64) where
  key : K
  value : UInt64
  deriving DecidableEq, Repr

def wordValue (e : Pair K) := Value.word e.value
/-- Relocation reads the placement digest and moves all remaining fields
    together. Maps store a key and a value. Byte indexes store an ordinal. -/
def Pair.bucket [KeyForm K] (x : Pair K) (fields : Pair K → List Value) :=
  Value.record (.word (KeyForm.hash x.key) :: fields x)
def binding [KeyForm K] (read : Pair K → Value) (x : Pair K) :=
  [KeyForm.stored x.key,read x]

def Pair.record [KeyForm K] (e : Pair K) (read : Pair K → Value := wordValue) : Value :=
  .record [.word (KeyForm.hash e.key),KeyForm.stored e.key,read e]

structure Table (K : Type := UInt64) where
  cells : Array (Option (Pair K))

namespace Table
variable {t : Table K}

def width (t : Table K) := t.cells.size
def at? (t : Table K) (i : Nat) := t.cells[i]?.join
def entries (t : Table K) := t.cells.toList.filterMap id
def len (t : Table K) := t.entries.length
def capacity (t : Table K) := room t.width

def get [DecidableEq K] (t : Table K) (key : K) : Option UInt64 :=
  (t.entries.find? (·.key == key)).map Pair.value

/-- Distinct keys index arbitrary resident values through `read`. The
    default representation holds the model's words directly. -/
def buckets [KeyForm K] (t : Table K) (read : Pair K → Value := wordValue) := t.cells.map (Option.map (·.record read))
def storage [KeyForm K] (t : Table K) (read : Pair K → Value := wordValue) : Value := .indexed t.len (t.buckets read)
def owner [KeyForm K] (t : Table K) (read : Pair K → Value := wordValue) : Value := .record [t.storage read,.word (mask t.width)]

def records [KeyForm K] (t : Table K) (fields : Pair K → List Value) := t.cells.map (Option.map (·.bucket fields))
def backing [KeyForm K] (t : Table K) (fields : Pair K → List Value) : Value := .indexed t.len (t.records fields)
theorem records_at [KeyForm K] (t : Table K) (i : Nat) (fields : Pair K → List Value) :
    (t.records fields)[i]?.join = (t.at? i).map (·.bucket fields) := by
  rw [records,Array.getElem?_map,at?]
  cases t.cells[i]? <;> rfl

@[simp] theorem records_size [KeyForm K] (t : Table K) (fields : Pair K → List Value) :
    (t.records fields).size = t.width := Array.size_map ..

theorem buckets_at [KeyForm K] (t : Table K) (i : Nat) (read : Pair K → Value := wordValue) :
    (t.buckets read)[i]?.join = (t.at? i).map (·.record read) :=
  t.records_at i (binding read)

@[simp] theorem buckets_size [KeyForm K] (t : Table K) (read : Pair K → Value := wordValue) :
    (t.buckets read).size = t.width := Array.size_map ..

theorem len_le (t : Table K) : t.len ≤ t.width := by
  simpa [len,entries,width] using List.length_filterMap_le id t.cells.toList

def dist [KeyForm K] (t : Table K) (k : K) (i : Nat) := distance t.width (KeyForm.home t.width k) i
def pos [KeyForm K] (t : Table K) (k : K) (d : Nat) := after t.width (KeyForm.home t.width k) d

def search [DecidableEq K] [KeyForm K] (t : Table K) (k : K) : MapProbe.Search (Pair K) := ⟨t.cells,KeyForm.home t.width k,(·.key == k)⟩

theorem inside (hit : t.at? i = some x) : i < t.width := MapProbe.Search.inside (s:=MapProbe.Search.mk t.cells 0 (fun _ => false)) hit

theorem member (t : Table K) (x : Pair K) : x ∈ t.entries ↔ ∃ i, t.at? i = some x :=
  (MapProbe.Search.mk t.cells 0 (fun _ => false)).member x

def Unique (t : Table K) := ∀ i j k v w,
  t.at? i = some ⟨k,v⟩ → t.at? j = some ⟨k,w⟩ → i = j

/-- Each resident is reachable from its home without crossing a vacancy. -/
def Reachable [KeyForm K] (t : Table K) := ∀ i x, t.at? i = some x → ∀ j < t.width,
  t.dist x.key j < t.dist x.key i → t.at? j ≠ none

structure Valid [KeyForm K] (t : Table K) : Prop where
  layout : Layout t.width
  load : t.len ≤ t.capacity
  unique : t.Unique
  reachable : t.Reachable

theorem missing [DecidableEq K] (t : Table K) (k : K) :
    t.get k = none ↔ ∀ i v, t.at? i ≠ some ⟨k,v⟩ := by
  simp only [get,Option.map_eq_none',List.find?_eq_none,beq_iff_eq,member]
  constructor
  · exact fun h i v e => h ⟨k,v⟩ ⟨i,e⟩ rfl
  · rintro h ⟨a,v⟩ ⟨i,hit⟩ rfl
    exact h i v hit

theorem present [DecidableEq K] (h : t.get k = some v) : ∃ i, t.at? i = some ⟨k,v⟩ := by
  obtain ⟨⟨a,b⟩,found,rfl⟩ := Option.map_eq_some'.mp h
  have eq := List.find?_some found
  have kEq : a = k := eq_of_beq eq
  cases kEq
  exact (member ..).mp (List.mem_of_find?_eq_some found)

theorem stored [DecidableEq K] (unique : t.Unique) (h : t.at? i = some ⟨k,v⟩) : t.get k = some v := by
  cases e : t.get k with
  | none => exact ((t.missing k).mp e i v h).elim
  | some w =>
    obtain ⟨j,hit⟩ := present e
    cases unique i j k v w h hit
    cases h.symm.trans hit
    rfl

theorem Unique.lookup [DecidableEq K] (u : t.Unique) : t.get k = some v ↔ ∃ i, t.at? i = some ⟨k,v⟩ :=
  ⟨present,fun ⟨_,hit⟩ => stored u hit⟩

theorem Valid.vacancy [KeyForm K] (v : t.Valid) (nz : t.width ≠ 0) : ∃ i < t.width, t.at? i = none :=
  (MapProbe.Search.mk t.cells 0 (fun _ => false)).vacancy (Nat.lt_of_le_of_lt v.load (v.layout.spare nz))

structure Equivalent [KeyForm K] [DecidableEq K] (t u : Table K) (width : Nat) : Prop where
  valid : u.Valid
  layout : u.width = width
  count : u.len = t.len
  lookup : ∀ k, u.get k = t.get k

end Table


theorem Pair.trivial (x : Pair) (m : Memory) : release x.record m = m := by
  simp [record,wordValue,KeyForm.stored,release]

def Table.disposed (t : Table K) (m : Memory) := {m with held := m.held - t.width}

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
