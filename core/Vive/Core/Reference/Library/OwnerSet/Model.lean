-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Model
import Vive.Core.Reference.Library.WordSet.Forest
import Vive.Core.Reference.Library.WordDeque.Image
import Vive.Core.Reference.Library.OwnerKey.Equal

/-! Membership scans all occupied slots by key contents. A consistent
    directory links each resident exactly once into its hash bucket. -/
namespace Vive.Core.Reference.Library.OwnerSet
open OwnerKey (Key)
open WordSet (Forest Location limit mask vacant found Cut)

def keys : SetProbe.Keys Key := ⟨Key.owner,Key.same,Key.hash,(·.cells.size)⟩

structure Table where
  forest : Forest
  slots : List (Option Key)
namespace Table
abbrev dir (t : Table) := t.forest.dir
abbrev cap (t : Table) := t.dir.cap
def top (t : Table) := t.slots.length
def at? (t : Table) (i : Nat) := t.slots[i]?.join
def items (t : Table) := t.slots.filterMap id
def lookup (t : Table) (k : Key) := t.items.find? (·.same k)
def nodes (t : Table) (k : Key) := t.forest.path (some (keys.home t.cap k))
def place (t : Table) : Location := fun i => t.slots[i]?.map (Option.map (keys.home t.cap))
def row (t : Table) : WordDeque.Image Value :=
  ⟨t.cap,t.items.length,fun i => (t.at? i).map Key.owner⟩
def owner (t : Table) := Value.record [t.row.storage,t.dir.owner,.word (mask t.cap),
  .word t.top.toUInt64,.word (t.dir.links vacant)]

structure Valid (t : Table) : Prop where
  fits : t.cap≤limit
  extent : t.top≤t.cap
  unique : ∀ i j x y, t.at? i=some x → t.at? j=some y → x.same y → i=j
  paths : t.forest.Valid t.place

variable {t : Table} {k : Key}
theorem member (t : Table) (x : Key) : x∈t.items ↔ ∃ i,t.at? i=some x := by
  rw [items,List.mem_filterMap]
  simp only [id_eq,exists_eq_right,List.mem_iff_getElem?,at?,Option.join_eq_some]

theorem Valid.resident (v : t.Valid) (h : i∈t.nodes k) : ∃ x, t.at? i=some x := by
  have route := (v.paths.mem _ _).1 h
  unfold place at route
  unfold at?
  cases e : t.slots[i]? with
  | none => simp [e] at route
  | some x =>
    cases x with
    | none => simp [e] at route
    | some y => exact ⟨y,rfl⟩

theorem Valid.routed (v : t.Valid) (e : t.at? i=some x) (same : x.same k) : i∈t.nodes k := by
  have h : t.slots[i]?=some (some x) := Option.join_eq_some.mp e
  have eq := Key.same_hash same
  apply (v.paths.mem ..).2
  simp [place,h,SetProbe.Keys.home,keys,eq]
end Table

structure Request where
  table : Table
  valid : table.Valid
  key : Key
  policy : RunPolicy
  mem : Memory

namespace Request
def get (r : Request) (i : Nat) := (r.table.at? i).getD r.key
def probe (r : Request) : SetProbe.Query keys where
  dir := r.table.dir
  fits := r.valid.fits
  count := r.table.items.length
  cells := r.table.row.cells
  key := r.key
  get := r.get
  nodes := r.table.nodes r.key
  walk := r.valid.paths.walk _
  slot := by
    intro i hit
    obtain ⟨x,e⟩ := r.valid.resident hit
    have inside : i<r.table.top := (List.getElem?_eq_some_iff.mp (Option.join_eq_some.mp e)).choose
    have lt := Nat.lt_of_lt_of_le inside r.valid.extent
    refine ⟨lt,?_⟩
    rw [r.table.row.read i lt]
    simp only [Table.row,get,e];rfl
  mem := r.mem
  policy := r.policy

def hit (r : Request) := r.table.lookup r.key
def index (r : Request) := found r.probe.cut

/-- A chain hit returns the allocation identified by a full scan. -/
theorem matching (r : Request) : r.index.map r.get = r.hit := by
  let accept := fun x : Key => x.same r.key
  have scan : r.hit=r.table.items.find? accept := rfl
  have chain : r.index=(r.table.nodes r.key).find? (fun i => accept (r.get i)) := Cut.first ..
  rw [scan,chain]
  cases h : (r.table.nodes r.key).find? (fun i => accept (r.get i)) with
  | none =>
    symm
    apply List.find?_eq_none.mpr
    intro x mem same
    obtain ⟨i,e⟩ := (r.table.member x).1 mem
    have inChain := r.valid.routed e same
    exact List.find?_eq_none.mp h i inChain (by simpa [get,e] using same)
  | some i =>
    obtain ⟨x,e⟩ := r.valid.resident (List.mem_of_find?_eq_some h)
    have eq : r.get i=x := by simp [get,e]
    have yes : accept x := by simpa [eq] using List.find?_some h
    cases f : r.table.items.find? accept with
    | none => exact (List.find?_eq_none.mp f x ((r.table.member x).2 ⟨i,e⟩) yes).elim
    | some y =>
      obtain ⟨j,w⟩ := (r.table.member y).1 (List.mem_of_find?_eq_some f)
      have other : accept y := List.find?_some f
      rw [r.valid.unique i j x y e w (Key.same_of_match yes other)] at e
      change some (r.get i)=some y
      rw [eq]
      exact e.symm.trans w
end Request
end Vive.Core.Reference.Library.OwnerSet
