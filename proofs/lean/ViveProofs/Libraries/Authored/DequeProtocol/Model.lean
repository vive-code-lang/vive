-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Open

/-! A caller-driven search either awaits the comparison at the
    wrap or narrows one contiguous physical interval. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core Reference Library Collection.Ring

structure Scan where
  base : Nat
  size : Nat
  back : Nat
  found : Bool
  start : Nat
  offset : Nat

namespace Scan
def initial (r : Data) : Scan := ⟨r.head,r.first,r.second,false,r.head,0⟩
variable (s : Scan)
def pos := s.base-s.start+s.offset
def active := s.back ≠ 0 ∨ s.size ≠ 0
instance : Decidable s.active := inferInstanceAs (Decidable (_ ∨ _))
def middle := if s.back=0 then s.base+s.size/2 else 0
def logical := if s.back=0 then s.pos+s.size/2 else s.size
def remaining := if s.back≠0 then s.size else if s.size/2=0 then 0 else s.size-s.size/2
def budget := if s.back=0 then s.size else s.size+s.back+1

structure Valid (r : Data) : Prop where
  start : s.start ≤ s.base
  physical : s.base+s.size ≤ r.cap
  range : s.pos+s.size ≤ r.len
  resident : ∀ i < s.size, r.bucket (s.pos+i) = s.base+i
  wrapped : s.back ≠ 0 → s = initial r

theorem begin_ (v : r.Valid) : (initial r).Valid r := by
  have := v.head_le
  refine ⟨Nat.le_refl _,by simp only [initial,Data.first]; omega,?_,?_,fun _ => rfl⟩
  · simp [pos,initial,Data.first,Nat.min_le_left]
  · intro i hi; simpa [pos,initial] using v.front i hi

theorem Valid.probe (v : Data.Valid r) (h : s.Valid r) (a : s.active) :
    s.logical < r.len ∧ r.bucket s.logical = s.middle := by
  by_cases back : s.back=0
  · have small : s.size/2 < s.size := by unfold active at a; omega
    simp only [logical,middle,back,↓reduceIte]
    exact ⟨by have := h.range; omega,h.resident _ small⟩
  · rw [logical,middle,if_neg back,if_neg back,h.wrapped back]
    have wrap : r.second ≠ 0 := by rw [h.wrapped back] at back; exact back
    exact ⟨by change r.first < r.len; unfold Data.second at wrap; omega,v.back 0 (by omega)⟩

def trim (skip keep : Nat) (hit : Bool) : Scan :=
  ⟨s.base+skip,keep,0,hit,s.start,s.offset⟩
theorem trimPos (start : s.start ≤ s.base) : (s.trim i n hit).pos = s.pos+i := by
  simp only [trim,pos]; omega
private theorem narrowed (h : s.Valid r) (fit : i+n ≤ s.size) (hit : Bool) :
    (s.trim i n hit).Valid r := by
  have ha := h.start
  have hp := h.physical
  have hr := h.range
  have at_ : (s.trim i n hit).pos = s.pos+i := s.trimPos ha
  refine ⟨by simp only [trim]; omega,by simp only [trim]; omega,by rw [at_]; simp only [trim]; omega,?_,by simp [trim]⟩
  intro j low
  change j < n at low
  rw [at_,Nat.add_assoc,h.resident (i+j) (by omega)]
  simp only [trim]; omega

def skip (order : Nat) :=
  if s.remaining=0 then (if order=0 then 1 else 0) else if order<2 then s.size/2 else 0
def next (order : Nat) : Scan :=
  if s.back=0 then s.trim (s.skip order) s.remaining (decide (s.remaining=0 ∧ order=1))
  else if order=1 then ⟨0,0,0,true,0,s.size⟩
  else if order=0 then ⟨0,s.back,0,false,0,s.size⟩
  else s.trim 0 s.size false

private theorem second (v : Data.Valid r) (low : n ≤ r.second) (hit : Bool) :
    (Scan.mk 0 n 0 hit 0 r.first).Valid r := by
  have := v.length
  have first : r.first ≤ r.len := Nat.min_le_left ..
  have high : r.first+n ≤ r.len := by unfold Data.second at low; omega
  refine ⟨Nat.le_refl _,show 0+n ≤ r.cap by omega,by simpa [pos] using high,?_,by simp⟩
  intro i small
  change i < n at small
  simpa [pos] using v.back i (by omega)

theorem Valid.step (v : Data.Valid r) (h : s.Valid r) (a : s.active) (order : Nat) :
    (s.next order).Valid r ∧ (s.next order).budget < s.budget := by
  by_cases back : s.back=0
  · have size : 0 < s.size := by unfold active at a; omega
    have rem : s.remaining < s.size := by simp only [remaining,back,ne_eq,not_true_eq_false,↓reduceIte]; split <;> omega
    have fit : s.skip order+s.remaining ≤ s.size := by
      simp only [skip,remaining,back,ne_eq,not_true_eq_false,↓reduceIte]
      repeat' split
      all_goals omega
    rw [next,if_pos back]
    exact ⟨s.narrowed h fit _,by simpa [budget,trim,back] using rem⟩
  · rw [next,if_neg back]
    split
    · exact ⟨by rw [h.wrapped back]; exact second v (Nat.zero_le _) true,by simp [budget,back]⟩
    · split
      · exact ⟨by rw [h.wrapped back]; exact second v (Nat.le_refl _) false,by simp [budget,back];omega⟩
      · exact ⟨s.narrowed h (by omega) _,by simp [budget,trim,back];omega⟩

structure Fits : Prop where
  base : s.base < 2^64
  size : s.size < 2^64
  back : s.back < 2^64
  middle : s.middle < 2^64
  remaining : s.remaining < 2^64
  start : s.start < 2^64
  offset : s.offset < 2^64
  pos : s.pos < 2^64

theorem Valid.fits (v : Data.Valid r) (h : s.Valid r) : s.Fits := by
  have p := h.physical
  have a := h.start
  have b := h.range
  have k := v.fits
  have c : s.back ≤ r.len := by
    by_cases z : s.back=0
    · omega
    · rw [h.wrapped z]; exact Nat.sub_le ..
  refine ⟨by omega,by omega,by omega,?_,?_,by omega,?_,by omega⟩
  · unfold middle; split <;> omega
  · unfold remaining; repeat' split
    all_goals omega
  · unfold pos at b; omega

end Scan
end ViveProofs.Libraries.Authored.DequeProtocol
