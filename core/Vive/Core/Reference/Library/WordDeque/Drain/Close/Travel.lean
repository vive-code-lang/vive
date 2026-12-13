-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Packing

/-! Moving a survivor across the vacant run translates the gap
    by one logical position. When the gap reaches the front or
    back, the survivors occupy the final ring. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

def left (v : Ring α) (i : Nat) : Side → Nat | .front => i | .back => v.len-i
def offset (s : Side) (i : Nat) := if s = .front then i-1 else i
def src (s : Side) (w i : Nat) := if s = .front then i-1 else i+w
def dst (s : Side) (w i : Nat) := if s = .front then i-1+w else i
def step (s : Side) (i : Nat) := if s = .front then i-1 else i+1
def stride (v : Ring α) (s : Side) := if s = .front then v.cap-1 else 1

variable {s : Side}
structure Trip (α : Type) [Resident α] (s : Side) where
  x : Context α
  k : Nat
  positive : 0 < x.d.width
  bound : k ≤ x.d.base.len
  active : 0 < left x.d.base k s
  saved : Slots

namespace Trip
abbrev v (t : Trip α s) := t.x.d.base
abbrev w (t : Trip α s) := t.x.d.width
def count (t : Trip α s) := left t.v t.k s
def source (t : Trip α s) := src s t.w t.k
def target (t : Trip α s) := dst s t.w t.k
def value (t : Trip α s) := t.v.get (offset s t.k)
def hop (t : Trip α s) := step s t.k
def finish (t : Trip α s) := Cursor.shift t.v t.w s
def image (t : Trip α s) := t.v.spread t.w t.k
def after (t : Trip α s) := t.v.spread t.w t.hop
def low (t : Trip α s) := offset s t.k

theorem valid (t : Trip α s) : t.v.Valid := t.x.valid.base
theorem room (t : Trip α s) : t.v.len+t.w ≤ t.v.cap := t.x.valid.space
theorem bounds (t : Trip α s) : t.low < t.v.len ∧ t.low+t.w < t.v.cap ∧ t.hop ≤ t.v.len := by
  have a := t.room
  have b : t.k ≤ t.v.len := t.bound
  have c : 0 < left t.v t.k s := t.active
  cases s <;> simp [low,offset,left,hop,step] at * <;> omega
theorem atSource (t : Trip α s) : t.source < t.v.cap := by
  have lt := t.bounds.2.1
  cases s <;> simp [source,src,low,offset] at * <;> omega
theorem atTarget (t : Trip α s) : t.target < t.v.cap := by
  have lt := t.bounds.2.1
  cases s <;> simp [target,dst,low,offset] at * <;> omega

theorem moved (t : Trip α s) :
    let a := t.v.pos t.source
    let b := t.v.pos t.target
    t.image.cell a = some t.value ∧ t.image.cell b = none ∧ (t.image.move a b).storage = t.after.storage := by
  have valid := t.valid
  have width : 0 < t.w := t.positive
  obtain ⟨live,lt,_⟩ := t.bounds
  have val := Ring.get_eq live
  cases s
  · obtain ⟨gap,src_⟩ := valid.gap_high width lt
    have travel := valid.gap_left width lt
    have more : 0 < t.k := t.active
    have last_ : t.low+1=t.k := by simp [low,offset]; omega
    rw [last_] at gap src_ travel
    exact ⟨src_.trans val,gap,travel⟩
  · obtain ⟨gap,src_⟩ := valid.gap_low width lt
    exact ⟨src_.trans val,gap,valid.gap_right width lt⟩

theorem remaining (t : Trip α s) : left t.v t.hop s = t.count-1 := by
  unfold hop count; cases s <;> simp [left,step]; omega

def next (t : Trip α s) (more : 1 < t.count) (saved : Slots) : Trip α s :=
  {t with k := t.hop,bound := t.bounds.2.2,active := by rw [t.remaining]; omega,saved}

theorem completed (t : Trip α s) (last : t.count=1) : t.after.storage = t.finish.image.storage := by
  have rest := t.remaining
  have bound := t.bounds.2.2
  rw [last] at rest
  unfold after finish
  cases s
  · have z : t.hop=0 := rest
    rw [z]; exact t.valid.spread_start t.room
  · have z : t.hop=t.v.len := by change t.v.len-t.hop = 0 at rest; omega
    rw [z]; exact t.valid.spread_end t.w
end Trip

def count (d : Cursor α) (s : Side) := left d.base d.selected.first s
variable {d : Cursor α}

theorem suffix (h : Cursor.Valid d) : count d .back = d.excess := by
  change d.base.len-d.selected.first=d.excess
  rw [h.survivors,Nat.add_sub_cancel_left]
theorem shorter (h : Cursor.Valid d) : count d d.side = min d.selected.first d.excess := by
  unfold Cursor.side
  split
  · rename_i lt; exact (Nat.min_eq_left (Nat.le_of_lt lt)).symm
  · rename_i ge; rw [suffix h,Nat.min_eq_right (Nat.le_of_not_gt ge)]

def first (x : Context α) (s : Side) (w : 0<x.d.width) (n : 0<count x.d s) (saved : Slots) : Trip α s :=
  ⟨x,x.d.selected.first,w,by rw [x.valid.survivors]; omega,n,saved⟩

theorem ready (x : Context α) (empty : ¬x.d.active) (s : Side) (z : count x.d s = 0) :
    x.d.image.storage = (Cursor.shift x.d.base x.d.width s).image.storage := by
  rw [x.valid.packed empty]
  cases s
  · change x.d.selected.first = 0 at z
    rw [z]; exact x.valid.base.spread_start x.valid.space
  · have same : x.d.selected.first=x.d.base.len := by
      have := x.valid.survivors
      change x.d.base.len-x.d.selected.first=0 at z
      omega
    rw [same]; exact x.valid.base.spread_end x.d.width

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
