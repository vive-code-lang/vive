-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Order

/-! A filter starts after the highest vacant bucket. Its remaining
    occupants are a suffix of the rotated row, in traversal order. -/
namespace Vive.Core.Reference.Library.WordMap.Filter
structure Cursor (K : Type) [KeyForm K] where
  t : Table K
  valid : t.Valid
  cut : Nat
  vacancy : 0<t.width → cut<t.width ∧ t.at? cut=none
  start : Option Nat
  first : start=none → ∀ i, cut<i → i<t.width → (t.at? i).isSome
  active : ∀ n, start=some n → 0<n ∧ n≤t.width
  read : Pair K → Value
  policy : RunPolicy
  mem : Memory

namespace Cursor
variable {K : Type} [KeyForm K]
def fresh (t : Table K) (v : t.Valid) (read : Pair K → Value) (policy : RunPolicy) (mem : Memory) : Cursor K where
  t := t
  valid := v
  cut := last t t.width
  vacancy h := by
    obtain ⟨lt,slot,_⟩ := vacant (v.vacancy (by omega))
    exact ⟨lt,slot⟩
  start := none
  first _ i a b := (vacant (v.vacancy (by omega))).2.2 i a b
  active _ no := by cases no
  read := read
  policy := policy
  mem := mem
def rank (x : Cursor K) := x.start.getD 1
def place (x : Cursor K) := after x.t.width x.cut
def begin_ (x : Cursor K) := if x.start.isSome then x.place x.rank else x.t.width
def rest (x : Cursor K) := (row x.t x.cut).drop x.rank
def pending (x : Cursor K) := contents x.t x.cut x.rank
def hit (x : Cursor K) := SetScan.first x.rest
def live (x : Cursor K) := x.hit.2.isSome
def index (x : Cursor K) := x.rank+x.hit.1-1
def slot (x : Cursor K) := x.place x.index
def units (x : Cursor K) :=
  if x.live then x.hit.1+(if x.start.isSome then 0 else x.t.width-x.cut) else 0

theorem initial (x : Cursor K) (h : x.start=none) : x.pending.Perm x.t.entries := by
  simp only [pending,rank,h,Option.getD_none]
  by_cases nz : 0<x.t.width
  · exact whole (x.vacancy nz).1 (x.vacancy nz).2
  · have nil : x.t.cells.toList=[] := List.eq_nil_of_length_eq_zero (by simpa [Table.width] using (show x.t.width=0 by omega))
    simp [contents,row,Table.entries,nil]
theorem fits (x : Cursor K) : x.pending.length<UInt64.size := by
  have le := List.length_filterMap_le (f:=id) x.rest
  change x.pending.length≤x.rest.length at le
  simp only [rest,List.length_drop,size] at le
  exact Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.sub_le ..)) x.valid.layout.fits
theorem firstKey (x : Cursor K) : x.hit.2=x.pending.head? := SetScan.resident _
theorem present (x : Cursor K) : x.live=decide (x.pending.length≠0) := by
  rw [live,firstKey];cases x.pending <;> simp
theorem positive (x : Cursor K) : 0<x.rank := by
  unfold rank;cases h:x.start
  · exact Nat.zero_lt_one
  · exact (x.active _ h).1
variable {x : Cursor K}
theorem bounds (h : x.live) : x.rank≤x.index ∧ x.index<x.t.width := by
  obtain ⟨k,e⟩ := Option.isSome_iff_exists.mp h
  have pos : 0<x.hit.1 := (SetScan.found x.rest e).1
  have le : x.hit.1≤x.rest.length := SetScan.bounded _
  simp only [rest,List.length_drop,size] at le
  unfold index;omega
theorem cutOK (h : x.live) : x.cut<x.t.width ∧ x.t.at? x.cut=none :=
  x.vacancy (Nat.zero_lt_of_lt (bounds h).2)
theorem resident (h : x.hit.2=some k) : x.t.at? x.slot=some k := by
  have yes : x.live := by rw [live,h];rfl
  obtain ⟨pos,slot⟩ := SetScan.found x.rest h
  change 0<x.hit.1 at pos
  change ((row x.t x.cut).drop x.rank)[x.hit.1-1]?=_ at slot
  rw [List.getElem?_drop,show x.rank+(x.hit.1-1)=x.index by unfold index;omega] at slot
  unfold Cursor.slot place;rw [←get (cutOK yes).1 (bounds yes).2,slot];rfl
theorem suffix (h : x.hit.2=some k) :
    x.pending=k::contents x.t x.cut (x.index+1) := by
  have pos : 0<x.hit.1 := (SetScan.found x.rest h).1
  have e : x.pending=x.hit.2.toList++(x.rest.drop x.hit.1).filterMap id := SetScan.emitted x.rest
  rw [h,rest,List.drop_drop,show x.rank+x.hit.1=x.index+1 by unfold index;omega] at e
  exact e

end Cursor
end Vive.Core.Reference.Library.WordMap.Filter
