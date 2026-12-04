-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Fields
import ViveProofs.Renderer.Views.Lanes.Storing

/-! Both windows keep their descriptors and base offsets
    throughout the scalar traversal. The cursor is the only
    input word that changes between iterations. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy
open Workers (WordVal)
open C.Views.Lanes (word)
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Template w p} {s : Slots} {j : Job} {i : UInt64}

structure At (a : Template w p) (s : Slots) (j : Job) (idx : UInt64) : Prop where
  size : w.vars.length ≤ s.size
  cursor : readWord s a.cursor = some idx
  limit : Lanes.limit w.vars s p.window.limit = some j.limit
  base : ∀ d, Lanes.limit w.vars s (p.side d).base = some (j.side d).offset
  region : ∀ d, readView s (a.toFields.side d) = some (j.side d).data

variable (h : At a s j i)
include h

theorem At.idx : a.cursor < s.size := Paint.bound h.cursor

theorem At.value_ : WordVal (lookup w.vars s) (word p.window.cursor) i := cell a.positions.1 h.cursor

theorem At.stop : WordVal (lookup w.vars s) p.window.limit.expr j.limit := Lanes.from_limit h.limit

theorem At.view (d) : getView w.vars s (p.side d).view d = some (j.side d).data := by
  have where_ : view? w.vars (p.side d).view d = some (a.toFields.side d) := by
    cases d
    · exact a.positions.2.1
    · exact a.positions.2.2.1
  simp [getView,where_,h.region]

theorem At.at_ (d) : (p.side d).capture w.vars s d = some (j.side d) := by
  have val := integer (Lanes.from_limit (h.base d))
  simp [Area.capture,h.view,val]

theorem At.capture (eq : i = j.first) : p.capture w.vars s = some j := by
  have src : p.source.capture w.vars s false = some j.src := h.at_ false
  have dst : p.target.capture w.vars s true = some j.dst := h.at_ true
  have idx := integer h.value_
  have limit := integer h.stop
  simp [Plan.capture,src,dst,idx,limit,eq]

private theorem At.change (idx : Nat) (safe : Safe w p a.toFields idx) (v t : UInt64)
    (first : readWord (slot s idx v) a.cursor = some t) : At a (slot s idx v) j t := by
  obtain ⟨ns,nd,bs,bd,bound⟩ := safe
  refine ⟨by simpa [slot] using h.size,first,?_,?_,?_⟩
  · rw [Lanes.away bound]; exact h.limit
  · intro d
    have away : (p.side d).base.away w.vars idx := by cases d <;> assumption
    rw [Lanes.away away]; exact h.base d
  · intro d
    have diff : idx ≠ a.toFields.side d := by cases d <;> assumption
    simpa [readView,slot,diff] using h.region d

theorem At.advance (x) : At a (slot s a.cursor x) j x :=
  h.change a.cursor a.positions.2.2.2 x x (by simp [readWord,slot,h.idx])

theorem At.scratch {idx : Nat} (ok : privateSlot a idx) (v : UInt64) : At a (slot s idx v) j i :=
  h.change idx ok.2 v i (by simpa [readWord,slot,ok.1] using h.cursor)

theorem At.offset (match_ : (p.side d).atIndex p.window.cursor e) :
    WordVal (lookup w.vars s) e ((j.side d).pos i) := by
  have idx := h.value_
  have first := Lanes.from_limit (h.base d)
  rcases match_ with ⟨zero,rfl⟩ | rfl | rfl
  · have origin : (j.side d).offset = 0 := by simpa [Lanes.limit,zero] using (h.base d).symm
    simpa [origin,Span.pos] using idx
  · exact (eval_binary .add first idx).trans (Words.add _ _)
  · rw [Span.pos,UInt64.add_comm]
    exact (eval_binary .add idx first).trans (Words.add _ _)

end ViveProofs.Renderer.Views.SpanCopy
