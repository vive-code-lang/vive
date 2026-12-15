-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Storage
import Vive.Core.Compaction

namespace ViveProofs.Libraries.BinaryHeap.Edit

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)
abbrev Cursor := Vive.Core.Compaction Value

def exposed (xs : List Value) : Cursor := ⟨#[],1,xs⟩
def filled (x : Value) (xs : List Value) : Cursor := ⟨#[x],0,xs⟩
def owner (cap : Nat) (xs : List Value) := Value.record [.compact cap (exposed xs)]

/-- Removing the root leaves every other parent ordered. -/
def Valid (k : Plan) (xs : List Value) := ∃ x, Ordered k (x::xs).toArray

structure Open (k : Plan) (xs : Storage) : Prop extends Ready k xs where
  below : Heap k.order (contents xs) 1 xs.size

theorem Open.empty : Open k #[] :=
  ⟨⟨by decide,fun _ h => by simp at h⟩,fun _ _ _ _ h => by simp at h⟩

private theorem Open.shorten {xs ys : Storage} (s : Ordered k xs) (fit : ys.size≤xs.size)
    (root : k.Ready (contents ys 0))
    (same : ∀ i, 0<i → i<ys.size → contents ys i=contents xs i) : Open k ys := by
  refine ⟨⟨Nat.lt_of_le_of_lt fit s.width,?_⟩,?_⟩
  · intro i live
    by_cases zero : i=0
    · subst i; exact root
    rw [same _ (by omega) live]
    exact s.keys i (by omega)
  intro p c par ch last_
  have := ch.higher
  rw [same p (by omega) (by omega),same c (by omega) last_]
  exact s.tree _ _ (by omega) ch (by omega)

theorem Valid.replace (s : Valid k xs) (key : k.Ready v) : Open k (v::xs).toArray := by
  obtain ⟨x,ok⟩ := s
  refine Open.shorten ok (by simp) (by simpa [contents] using key) ?_
  rintro (_|i) pos _
  · omega
  simp [contents]

theorem Valid.relocate (s : Valid k (xs++[v])) : Open k (v::xs).toArray := by
  obtain ⟨x,ok⟩ := s
  have key := ok.keys (xs.length+1) (by simp)
  refine Open.shorten ok (by simp) (by simpa [contents] using key) ?_
  rintro (_|i) pos inside
  · omega
  have low : i<xs.length := by simpa using inside
  simp [contents,List.getElem?_append_left low]

theorem filled_close : (filled x xs).close=some (x::xs).toArray := by
  simp [filled,Vive.Core.Compaction.close,Vive.Core.Compaction.finish,Vive.Core.Compaction.contents]

def relocate (xs : List Value) := match xs.getLast? with
  | none => #[]
  | some x => (x::xs.dropLast).toArray

end ViveProofs.Libraries.BinaryHeap.Edit
