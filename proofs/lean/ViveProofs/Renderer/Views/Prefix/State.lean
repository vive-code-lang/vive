-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Tile
import ViveProofs.Renderer.Views.Lanes.Storing
import Vive.C.Views.Prefix.Run
import ViveProofs.Renderer.Words.LowBits

namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Paint (slot)
open C.Views.Lanes (word number)
open Workers (WordVal)
variable {w : Worker} {p : Plan} {a : Shape w p} {s t : Slots}
variable {d : Descriptor} {hi i z : UInt64}

structure At (a : Shape w p) (s : Slots) (d : Descriptor) (hi i z : UInt64) : Prop where
  size : w.vars.length ≤ s.size
  ptr : readView s a.fields.view = some d
  end_ : Lanes.limit w.vars s p.window.limit = some hi
  cursor : readWord s a.fields.cursor = some i
  carry : readWord s a.fields.state = some z

variable (h : At a s d hi i z)
include h

theorem At.input : getView w.vars s p.window.source = some d := by simp [getView,readonly a.pos.1,h.ptr]
theorem At.output : getView w.vars s p.window.source true = some d := by simp [getView,a.pos.1,h.ptr]
theorem At.index : WordVal (lookup w.vars s) (word p.window.cursor) i := cell a.pos.2.1 h.cursor
theorem At.seed : WordVal (lookup w.vars s) (word p.state) z := cell a.pos.2.2.1 h.carry
theorem At.limit : WordVal (lookup w.vars s) p.window.limit.expr hi := Lanes.from_limit h.end_
theorem At.temp : a.fields.sample < s.size := Nat.lt_of_lt_of_le (number_bound a.pos.2.2.2.1) h.size
theorem At.work : a.fields.work < s.size := Nat.lt_of_lt_of_le (number_bound a.pos.2.2.2.2.1) h.size

theorem At.change (v : UInt64) (mem : k ∈ [a.fields.cursor,a.fields.state,a.fields.sample,a.fields.work]) :
    At a (slot s k v) d hi (if k = a.fields.cursor then v else i) (if k = a.fields.state then v else z) := by
  have ns : k ≠ a.fields.view := by
    have uniq := a.pos.2.2.2.2.2.2.2.1
    simp at uniq mem
    omega
  refine ⟨by simpa [slot] using h.size, by simpa [slot,readView,ns] using h.ptr,?_,?_,?_⟩
  · rw [Lanes.away (List.all_eq_true.mp a.pos.2.2.2.2.2.2.2.2 k mem)]
    exact h.end_
  · by_cases e : k = a.fields.cursor
    · simp [slot,e,readWord,Paint.bound h.cursor]
    · simpa [slot,e,readWord] using h.cursor
  · by_cases e : k = a.fields.state
    · simp [slot,e,readWord,Paint.bound h.carry]
    · simpa [slot,e,readWord] using h.carry

omit h
theorem distinct (a : Shape w p) : a.fields.cursor ≠ a.fields.state ∧
    a.fields.sample ≠ a.fields.cursor ∧ a.fields.sample ≠ a.fields.state ∧
    a.fields.work ≠ a.fields.cursor ∧ a.fields.work ≠ a.fields.state ∧ a.fields.work ≠ a.fields.sample := by
  have uniq := a.pos.2.2.2.2.2.2.2.1
  simp at uniq
  omega

include h
theorem At.read (v) : At a (slot s a.fields.sample v) d hi i z := by
  simpa [distinct a] using h.change v (k:=a.fields.sample) (by simp)
theorem At.tmp (v) : At a (slot s a.fields.work v) d hi i z := by
  simpa [distinct a] using h.change v (k:=a.fields.work) (by simp)
theorem At.put (v) : At a (slot s a.fields.state v) d hi i v := by
  simpa [(distinct a).1.symm] using h.change v (k:=a.fields.state) (by simp)
theorem At.next (idx) : At a (slot s a.fields.cursor idx) d hi idx z := by
  simpa [distinct a] using h.change idx (k:=a.fields.cursor) (by simp)

end ViveProofs.Renderer.Views.Prefix
