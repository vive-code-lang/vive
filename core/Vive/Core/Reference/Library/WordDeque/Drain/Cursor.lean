-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Image.Gap
import Vive.Core.Reference.Library.WordDeque.Ends
import Vive.Core.Reference.Library.WordDeque.Scalar

/-! A drain owns the entire backing. Its selected half-open
    interval contains one unread subinterval. Original residents
    outside the selected interval are the eventual survivors. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

structure Cursor (α : Type := UInt64) [Resident α] where
  v : Ring α
  selected : Window
  unread : Window
  deriving DecidableEq

namespace Cursor
variable {d : Cursor α}
structure Valid (d : Cursor α) : Prop where
  ring : d.v.Valid
  first : d.selected.first ≤ d.unread.first
  order : d.unread.first ≤ d.unread.stop
  stop : d.unread.stop ≤ d.selected.stop
  bound : d.selected.stop ≤ d.v.len

theorem Valid.unread (h : d.Valid) : d.unread.Valid d.v := ⟨h.order,Nat.le_trans h.stop h.bound⟩
theorem Valid.selected (h : d.Valid) : d.selected.Valid d.v := ⟨Nat.le_trans h.first (Nat.le_trans h.order h.stop),h.bound⟩

def create (v : Ring α) (w : Window) : Cursor α := ⟨v,w,w⟩
theorem create_valid {v : Ring α} (h : v.Valid) (w : Window.Valid t v) : (create v t).Valid := ⟨h,Nat.le_refl _,w.order,Nat.le_refl _,w.bound⟩

def left (d : Cursor α) := d.unread.left
def remaining (d : Cursor α) := d.unread.items d.v
def excess (d : Cursor α) := d.v.len-d.selected.stop
def survivors (d : Cursor α) := d.v.items.take d.selected.first ++ d.v.items.drop d.selected.stop
def count (d : Cursor α) := d.v.len-d.selected.left+d.left
def active (d : Cursor α) := d.unread.first < d.unread.stop
instance (d : Cursor α) : Decidable d.active := inferInstanceAs (Decidable (_ < _))

theorem Valid.remainder (h : d.Valid) : d.remaining.length = d.left := h.unread.length
theorem Valid.length (h : d.Valid) : d.survivors.length = d.v.len-d.selected.left := by
  have a := h.selected.order
  have b := h.bound
  unfold survivors Ring.len Window.left at *
  simp; omega
theorem Valid.total (h : d.Valid) : d.survivors.length + d.remaining.length = d.count := by
  rw [h.length,h.remainder]; rfl

def pos (d : Cursor α) : Side → Nat | .front => d.unread.first | .back => d.unread.last
def itemAt (d : Cursor α) (s : Side) := d.v.get (d.pos s)
def window (w : Window) : Side → Window | .front => w.advance | .back => w.retreat
def next (d : Cursor α) (s : Side) := {d with unread := window d.unread s}
def observed (d : Cursor α) : Side → Option α | .front => d.remaining.head? | .back => d.remaining.getLast?

theorem Valid.position (h : d.Valid) (live : d.active) (s : Side) : d.pos s < d.v.len := by
  cases s
  · exact h.unread.first_live live
  · exact h.unread.last_live live
theorem Valid.front (h : d.Valid) (live : d.active) :
    d.remaining = d.itemAt .front :: (d.next .front).remaining := h.unread.front live
theorem Valid.back (h : d.Valid) (live : d.active) :
    d.remaining = (d.next .back).remaining ++ [d.itemAt .back] := h.unread.back live
theorem Valid.read (h : d.Valid) (live : d.active) (s : Side) : d.observed s = some (d.itemAt s) := by
  cases s
  · rw [observed,h.front live]; rfl
  · rw [observed,h.back live]; simp
theorem Valid.exhausted (h : d.Valid) (empty : ¬d.active) (s : Side) :
    d.remaining = [] ∧ d.observed s = none ∧ d.next s = d := by
  obtain ⟨eq,a,b⟩ := h.unread.exhausted (Nat.le_of_not_gt empty)
  cases s <;> simp [remaining,observed,eq,next,window,a,b]

theorem Valid.next (h : d.Valid) (s : Side) : (d.next s).Valid := by
  by_cases act : d.active
  · have a := h.first
    have b := h.stop
    have ok : d.unread.first < d.unread.stop := act
    cases s <;> simp only [Cursor.next,window,Window.advance,Window.retreat,ok,↓reduceIte]
    all_goals refine ⟨h.ring,?_,?_,?_,h.bound⟩ <;> dsimp only <;> omega
  · rw [(h.exhausted act s).2.2]; exact h

@[simp] theorem next_survivors (d : Cursor α) (s) : (d.next s).survivors = d.survivors := rfl
theorem Valid.decreased (h : d.Valid) (s : Side) (a : d.active) : (d.next s).left + 1 = d.left := by
  rw [←(h.next s).remainder,←h.remainder]
  cases s
  · rw [h.front a]; rfl
  · rw [h.back a]; simp
theorem Valid.reduced (h : d.Valid) (s : Side) (a : d.active) : (d.next s).count = d.count-1 := by
  have t := h.decreased s a
  change d.v.len-d.selected.left+(d.next s).left = d.v.len-d.selected.left+d.left-1
  omega

end Cursor

structure Context (α : Type := UInt64) [Resident α] where
  d : Cursor α
  valid : d.Valid
  policy : RunPolicy
  mem : Memory
def Context.advance (x : Context α) (s : Side) := {x with d := x.d.next s,valid := x.valid.next s}

end Drain

end Vive.Core.Reference.Library.WordDeque
