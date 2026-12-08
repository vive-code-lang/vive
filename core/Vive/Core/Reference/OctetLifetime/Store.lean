-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Backing

namespace Vive.Core.Reference.OctetLifetime
open Interleaving (valid)

/-- The two fields used by the temporary loan allocator. Interior
    vacancies are kept until the last occupied region above them ends. -/
abbrev Store := MProd (Array ByteArray) (Std.HashSet Nat)
def store (m : Memory) : Store := ⟨m.regions,m.vacantRegions⟩

namespace Store

def read (s : Store) (r : Nat) := if s.snd.contains r then none else s.fst[r]?
def extent (s : Store) (r : Nat) := (s.read r).map ByteArray.size
def Bounded (s : Store) := ∀ i, s.snd.contains i = true → i < s.fst.size

structure Packed (s : Store) : Prop where
  bounds : s.Bounded
  tail : s.snd.contains (s.fst.size-1) = false

variable {s t : Store} {r i : Nat} {data : ByteArray}

theorem read_iff : s.read i = some data ↔ s.snd.contains i = false ∧ s.fst[i]? = some data := by
  unfold read; split <;> simp_all

theorem inside (got : s.read i = some data) : i < s.fst.size := (Array.getElem?_eq_some_iff.mp (read_iff.mp got).2).1

theorem payload (got : s.read i = some data) : s.fst[i]! = data := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,(read_iff.mp got).2]; rfl

theorem outside (bound : s.fst.size ≤ i) : s.read i = none := by simp [read,bound]

theorem Bounded.outside (h : s.Bounded) (bound : s.fst.size ≤ i) : s.snd.contains i = false :=
  Bool.eq_false_iff.mpr fun yes => Nat.not_lt_of_ge bound (h i yes)

theorem Packed.last (sane : s.Packed) (bound : 0 < s.fst.size) : ∃ data, s.read (s.fst.size-1) = some data :=
  ⟨_,read_iff.mpr ⟨sane.tail,getElem?_pos s.fst _ (by omega)⟩⟩

private theorem Packed.shorter (sane : s.Packed) (same : s.extent = t.extent) : s.fst.size ≤ t.fst.size := by
  by_cases h : s.fst.size ≤ t.fst.size
  · exact h
  obtain ⟨data,occupied⟩ := sane.last (by omega)
  have eq := congrFun same (s.fst.size-1)
  have unheld := outside (s := t) (i := s.fst.size-1) (by omega)
  simp [extent,occupied,unheld] at eq

/-- Equal occupied extents determine the length and the entire
    vacancy set of a packed store. -/
theorem Packed.positions (before : s.Packed) (after : t.Packed) (same : s.extent = t.extent) :
    t.fst.size = s.fst.size ∧ ∀ i, t.snd.contains i = s.snd.contains i := by
  have size := Nat.le_antisymm (after.shorter same.symm) (before.shorter same)
  refine ⟨size,?_⟩
  intro i
  by_cases bound : i < s.fst.size
  · have eq := congrFun same i
    simp [extent,read,bound,show i < t.fst.size by omega] at eq
    cases a : s.snd.contains i <;> cases b : t.snd.contains i <;> simp_all
  · rw [after.bounds.outside (by omega),before.bounds.outside (by omega)]

def push (s : Store) (data : ByteArray) : Store := ⟨s.fst.push data,s.snd⟩

theorem Bounded.push (h : s.Bounded) (data : ByteArray) : (s.push data).Packed :=
  ⟨fun i yes => by simpa [Store.push] using Nat.lt_succ_of_lt (h i yes),by simpa [Store.push] using h.outside (Nat.le_refl _)⟩

theorem read_push (h : s.Bounded) (data : ByteArray) (i : Nat) :
    (s.push data).read i = if i = s.fst.size then some data else s.read i := by
  by_cases eq : i = s.fst.size
  · subst i
    simp [read,push,h.outside (Nat.le_refl _),Array.getElem?_push]
  · simp [read,push,eq,Array.getElem?_push]

/-- A materialized loan occupies a slot in the store. A descriptor
    carrying immutable bytes holds no such slot. -/
def held (s : Store) (r : ByteRegion) := r.stored?.bind s.read

theorem held_at (has : s.held region = some data) : ∃ i, region = .stored i ∧ s.read i = some data := by
  cases region
  · exact ⟨_,rfl,has⟩
  · contradiction

theorem held_payload (has : s.held region = some data) : s.fst[region]! = data := by
  obtain ⟨_,rfl,found⟩ := held_at has
  exact payload found

end Store

theorem valid_immutable (region : v.region = .immutable data) :
    valid m v ↔ v.start + v.length ≤ data.size := by
  simp [valid,region,ByteRegion.valid,ByteRegion.stored?,ByteArray.size]

theorem valid_iff (stored : v.region = .stored i) :
    valid m v ↔ ∃ data, (store m).read i = some data ∧ v.start+v.length ≤ data.size := by
  simp only [valid,stored,ByteRegion.valid,ByteRegion.stored?,ByteRegion.get_stored,Option.all]
  constructor
  · rintro ⟨inside,room,full⟩
    refine ⟨m.regions[i],Store.read_iff.mpr ⟨by simpa [store] using full,getElem?_pos m.regions i inside⟩,?_⟩
    rw [getElem!_pos m.regions i inside] at room
    exact room
  · rintro ⟨data,found,room⟩
    have at_ : m.regions[i]! = data := Store.payload found
    exact ⟨Store.inside found,by rwa [at_],by simpa [store] using (Store.read_iff.mp found).1⟩

theorem valid_extent (stored : v.region = .stored i) :
    valid m v ↔ ∃ n, (store m).extent i = some n ∧ v.start+v.length ≤ n := by
  rw [valid_iff stored]; unfold Store.extent
  cases (store m).read i <;> simp

theorem valid_held (read : (store m).held v.region = some data) (fits : v.start+v.length ≤ data.size) :
    valid m v := by
  obtain ⟨_,stored,found⟩ := Store.held_at read
  exact (valid_iff stored).mpr ⟨_,found,fits⟩

end Vive.Core.Reference.OctetLifetime
