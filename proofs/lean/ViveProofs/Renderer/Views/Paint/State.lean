-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Paint
import ViveProofs.Renderer.Views.Paint.Opening

/-! The ordinary fallback sees the private cursor in its index
    slot. The bulk worker retains its original slots until its
    final publication. Both executions share the current heap. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

open Workers (WordVal)
variable {s : Slots} {x : UInt64} {i : Nat} {vars : Vars}

def slot (s : Slots) (i : Nat) (pos : UInt64) := s.set! i (some (.word pos))

theorem bound (hit : readWord s i = some x) : i < s.size := by
  unfold readWord at hit
  split at hit
  · rename_i _ e
    exact (Array.getElem?_eq_some_iff.mp e).1
  · contradiction

theorem retain (hit : readWord s i = some x) : slot s i x = s := by
  have got : s[i]? = some (some (.word x)) := by unfold readWord at hit; split at hit <;> cases hit; assumption
  obtain ⟨ok,cell_⟩ := Array.getElem?_eq_some_iff.mp got
  simp [slot,ok,←cell_,Array.setIfInBounds]

theorem replace (a b : UInt64) (ok : i < s.size) : slot (slot s i a) i b = slot s i b := by
  simp [slot,Array.set!_eq_setIfInBounds,Array.setIfInBounds,ok]

theorem replace_pair (a b x y : UInt64) (first : i < s.size) (second : j < s.size) :
    slot (slot (slot (slot s i a) j b) i x) j y = slot (slot s i x) j y := by
  apply Array.ext_getElem?
  intro n
  by_cases hj : j = n
  · subst n
    simp [slot, second]
  by_cases hi : i = n
  · subst n
    simp [slot, hj, first]
  · simp [slot, hi, hj]

theorem storeSlot (where_ : word? vars key = some i) (ok : i < s.size) :
    putWord vars s key x = some (slot s i x) := by
  simp [putWord,(wide where_).1,(wide where_).2,ok,convert,guard,slot]

theorem slotValue (where_ : word? vars key = some i) (ok : i < s.size) (x : UInt64) :
    WordVal (lookup vars (slot s i x)) (operand key) x :=
  cell where_ (by simp [readWord,slot,ok])

structure Captures (j : Job) (vars : Vars) (s : Slots) (i : Nat) : Prop where
  index : word? vars j.plan.index = some i
  live : i < s.size
  stop : ∀ x, WordVal (lookup vars (slot s i x)) j.plan.limit j.stop
  len : ∀ x, getView vars (slot s i x) j.plan.view = some j.target
  dst : ∀ x, getView vars (slot s i x) j.plan.view true = some j.target
  color : ∀ x, WordVal (lookup vars (slot s i x)) j.plan.color j.color
  room : j.stop.toNat ≤ j.target.len.toNat
  byte : j.color.toNat ≤ 255

def shadow (r : Route) (i : Nat) (c : Cursor) (f : Frame) : Frame :=
  ⟨r.label c.job.plan c.phase,slot f.slots i c.pos,f.heap⟩

structure At (r : Route) (i : Nat) (w : C.Views.Worker) (c : Cursor) (f : Frame) : Prop where
  shape : r.shape c.job.plan w
  input : Captures c.job w.vars f.slots i
  span : c.pos.toNat ≤ c.job.stop.toNat
  active : c.phase = .store ∨ c.phase = .increment → c.pos.toNat < c.job.stop.toNat

abbrev Tracked (w : C.Views.Worker) (c : Cursor) (f ref : Frame) :=
  ∃ r i, At r i w c f ∧ shadow r i c f = ref

end ViveProofs.Renderer.Views.Paint
