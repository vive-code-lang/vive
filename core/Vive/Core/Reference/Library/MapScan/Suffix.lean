-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Model

/-! Relate an occupied bucket to the suffix of unvisited pairs. -/
namespace Vive.Core.Reference.Library.MapScan
def Table.items (t : Table) (i : Nat) := (t.entries.toList.drop i).filterMap id
private theorem unpack (t : Table) (i : Nat) (lo : i<t.width) :
    t.items i=(t.item i).toList ++ t.items (i+1) := by
  have lt : i<t.entries.toList.length := by simpa [Table.width] using lo
  unfold Table.items Table.item
  rw [List.drop_eq_getElem_cons lt,Array.getElem?_eq_getElem (show i<t.entries.size from lo)]
  simp only [Array.getElem_toList]
  cases t.entries[i] <;> rfl
private theorem skip (t : Table) (n i : Nat) (bound : i+n≤t.width)
    (holes : ∀ j, i≤j → j<i+n → t.item j=none) : t.items i=t.items (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [unpack t i (by omega),holes i (by omega) (by omega)]
    change t.items (i+1)=_
    have e := ih (i+1) (by omega) (fun j lo hi => holes j (by omega) (by omega))
    rw [show i+n.succ=i+1+n by omega]
    exact e
private theorem finish (t : Table) (i : Nat) (h : t.width≤i) : t.items i=[] := by
  unfold Table.items; rw [List.drop_eq_nil_of_le (by simpa [Table.width] using h)];rfl
def Request.items (x : Request) := x.t.items x.start.toNat
def Request.remaining (x : Request) := x.items.length
def Request.advance (x : Request) := {x with start:=x.stop.toUInt64}
theorem Request.left_fit (x : Request) : x.remaining < UInt64.size := by
  have h := List.length_filterMap_le (f:=id) (x.t.entries.toList.drop x.start.toNat)
  have b := x.t.fits
  simp only [remaining,items,Table.items,List.length_drop,Array.length_toList] at *
  omega
theorem Request.suffix (x : Request) :
    x.items=x.hit.toList++x.advance.items := by
  obtain ⟨pos,gap⟩ := x.first
  have skip_ (h : x.start.toNat≤x.pos) (b : x.pos≤x.t.width) : x.items=x.t.items x.pos := by
    have e := skip x.t (x.pos-x.start.toNat) x.start.toNat (by omega)
      (fun j lo hi => gap j lo (by omega))
    rw [show x.start.toNat+(x.pos-x.start.toNat)=x.pos by omega] at e
    exact e
  have next : x.advance.items=x.t.items x.stop := by simp [items,advance,UInt64.toNat_ofNat_of_lt' x.fit]
  rw [next]
  rcases pos with end_ | ⟨lo,hi,live⟩
  · rw [show x.stop=max x.start.toNat x.t.width by simp [stop,x.miss end_],x.miss end_]
    by_cases before : x.start.toNat≤x.pos
    · rw [skip_ before (by omega),end_,Nat.max_eq_right (by omega)];rfl
    · rw [Nat.max_eq_left (by omega)];rfl
  · rw [skip_ lo (by omega),unpack _ _ hi,show x.stop=x.pos+1 by simp [stop,live]];rfl
theorem Request.present (x : Request) : x.hit.isSome = decide (x.remaining≠0) := by
  unfold remaining;rw [x.suffix]
  cases found : x.hit
  · have bound : x.t.width≤x.stop := by simp only [stop,found];exact Nat.le_max_right ..
    have empty : x.advance.items=[] := by
      simp only [items,advance,UInt64.toNat_ofNat_of_lt' x.fit,finish _ _ bound]
    simp [empty]
  · simp
theorem Request.step (x : Request) (h : x.hit.isSome) : x.remaining=x.advance.remaining+1 := by
  unfold remaining;rw [x.suffix]
  cases found:x.hit <;> simp_all
theorem Request.found (x : Request) (h : x.hit.isSome) : x.start.toNat≤x.pos ∧ x.pos<x.t.width := by
  rcases x.first.1 with e | ⟨lo,hi,_⟩
  · rw [x.miss e] at h; contradiction
  · exact ⟨lo,hi⟩
theorem Request.next_start (x : Request) (live : x.hit.isSome) : x.advance.start.toNat=x.pos+1 := by
  change x.stop.toUInt64.toNat=_
  rw [UInt64.toNat_ofNat_of_lt' x.fit]; simp [stop,live]
theorem Request.whole (x : Request) (bound : x.start.toNat ≤ x.t.width)
    (holes : ∀ i, i < x.start.toNat → x.t.item i = none) : x.t.len = x.remaining := by
  have h := skip x.t x.start.toNat 0 (by omega) (fun i _ hi => holes i (by omega))
  rw [Nat.zero_add] at h
  exact congrArg List.length h
end Vive.Core.Reference.Library.MapScan
