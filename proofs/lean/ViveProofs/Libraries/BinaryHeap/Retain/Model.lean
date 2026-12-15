-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.End

namespace ViveProofs.Libraries.BinaryHeap.Retain

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

/-- Pending residents occupy an unvisited prefix. Once the prefix and
    tail are exchanged, close must rebuild the whole heap. -/
structure State where
  cap : Nat
  xs : Storage
  todo : Nat
  dirty : Bool
  fit : xs.size<UInt64.size
  live : todo≤xs.size

namespace State

def fields (s : State) := [Value.buffer s.cap s.xs,.word s.todo.toUInt64,.word (if s.dirty then 1 else 0)]
def owner (s : State) := Value.record s.fields
def start (cap : Nat) (xs : Storage) (fit : xs.size<UInt64.size) : State :=
  ⟨cap,xs,xs.size,false,fit,Nat.le_refl _⟩
def keep (s : State) : State := {s with todo:=s.todo-1,live:=by have:=s.live; omega}

def item (s : State) := contents s.xs (s.todo-1)
def moved (s : State) (on : 0<s.todo) :=
  if s.todo=s.xs.size then s.xs
  else s.xs.swap (s.todo-1) (s.xs.size-1) (by have:=s.live;omega) (by have:=s.live;omega)

theorem count (s : State) (on : 0<s.todo) : (s.moved on).size=s.xs.size := by
  unfold moved
  split <;> simp

theorem back (s : State) (on : 0<s.todo) : (s.moved on).back?=some s.item := by
  have := s.live
  have width := s.count on
  unfold Array.back?
  rw [width,at_ (by omega : s.xs.size-1<(s.moved on).size)]
  unfold item moved
  split
  · rename_i same
    rw [same]
  rw [Resident.Window.contents_swap,swap_right]

def remove (s : State) (on : 0<s.todo) : State :=
  {s with xs:=(s.moved on).pop,todo:=s.todo-1,dirty:=if s.todo=s.xs.size then s.dirty else true,
          fit:=by rw [Array.size_pop,count];have:=s.fit;omega,
          live:=by rw [Array.size_pop,count];have:=s.live;omega}

theorem unvisited (s : State) (on : 0<s.todo) (i : Nat) (hit : i<s.todo-1) :
    contents (s.remove on).xs i=contents s.xs i := by
  have bound := s.live
  change contents (s.moved on).pop i=_
  rw [pop_read (by rw [Array.size_pop,count];omega)]
  unfold moved
  split
  · rfl
  rw [Resident.Window.contents_swap,swap_away (by omega) (by omega)]

end State

structure Valid (k : Plan) (s : State) : Prop where
  ready : Ready k s.xs
  clean : s.dirty=false → Heap k.order (contents s.xs) 0 s.xs.size

theorem Valid.start (ok : Ordered k xs) : Valid k (.start cap xs ok.width) :=
  ⟨ok.toReady,fun _ => ok.tree⟩

theorem Valid.keep (ok : Valid k s) : Valid k s.keep := ⟨ok.ready,ok.clean⟩

theorem Valid.remove (ok : Valid k s) (on : 0<s.todo) : Valid k (s.remove on) := by
  have bound := s.live
  by_cases same : s.todo=s.xs.size
  · constructor
    · simpa only [State.remove,State.moved,if_pos same] using ok.ready.pop
    simp only [State.remove,State.moved,if_pos same]
    intro clean p c low edge high
    rw [pop_read (Nat.lt_trans edge.higher high),pop_read high]
    exact ok.clean clean p c low edge (by rw [Array.size_pop] at high;omega)
  constructor
  · simpa only [State.remove,State.moved,if_neg same] using
      (ok.ready.swap (i:=s.todo-1) (j:=s.xs.size-1) (by omega) (by omega)).pop
  simp [State.remove,same]

end ViveProofs.Libraries.BinaryHeap.Retain
