-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Storage

namespace ViveProofs.Libraries.BinaryHeap.Append

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)
open Resident (Storage contents)

structure HeapAt (k : Plan) where
  cap : Nat
  xs : Storage
  ordered : Ordered k xs
  capacity : cap<UInt64.size

def HeapAt.owner (s : HeapAt k) := object s.cap s.xs
def pair (x y : HeapAt k) := #[some x.owner,some y.owner]

/-- Storage is reused from the heap with enough room, or the
    larger heap when both or neither would need to grow. -/
def total (a b : HeapAt k) := a.xs.size+b.xs.size
def prefer (x y : HeapAt k) : Prop :=
  if (decide (total x y≤x.cap) == decide (total x y≤y.cap)) then y.xs.size≤x.xs.size else total x y≤x.cap
instance (x y : HeapAt k) : Decidable (prefer x y) := by unfold prefer; infer_instance

def collect (a b : Storage) := (a.toList++b.toList.reverse).toArray

theorem count (a b : Storage) : (collect a b).size=a.size+b.size := by simp [collect]
theorem step (a b : Storage) (x : Value) : collect a (b.push x)=collect (a.push x) b := by simp [collect]

private theorem member (s : HeapAt k) (h : x∈s.xs.toList) : k.Ready x := by
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem h
  have live : i<s.xs.size := by simpa using lt
  simpa [contents,live] using s.ordered.keys i live

theorem combined (a b : HeapAt k) (fit : total a b<UInt64.size) :
    Ready k (collect a.xs b.xs) ∧ Heap k.order (contents (collect a.xs b.xs)) 0 a.xs.size := by
  refine ⟨⟨by rw [count];exact fit,?_⟩,?_⟩
  · intro i low
    have h : contents (collect a.xs b.xs) i ∈ (collect a.xs b.xs).toList := by simp [contents,low]
    simp only [collect,List.toList_toArray,List.mem_append,List.mem_reverse] at h
    exact h.elim (member a) (member b)
  have same (i : Nat) (low : i<a.xs.size) : contents (collect a.xs b.xs) i=contents a.xs i := by
    simp [contents,collect,List.getElem?_append_left (show i<a.xs.toList.length by simpa using low)]
  intro p c lo edge live
  rw [same _ live,same _ (Nat.lt_trans edge.higher live)]
  exact a.ordered.tree p c lo edge live

def room (a b : HeapAt k) := max a.cap (total a b)
def request (a b : HeapAt k) (pol : RunPolicy) (m : Memory) := Reference.request pol m (total a b-a.cap)
def output (a b : HeapAt k) (ys : Storage) := #[some (object (room a b) ys),some (object b.cap #[])]

def joined (a b : HeapAt k) (old : Slots) (pol : RunPolicy) (m : Memory) : Post := fun ok fields mem =>
  ok=(request a b pol m).1 ∧ mem=(request a b pol m).2 ∧
  if ok then ∃ ys, fields=output a b ys ∧ Repaired k (total a b) (collect a.xs b.xs) ys else fields=old

def post (x y : HeapAt k) (pol : RunPolicy) (m : Memory) : Post :=
  if y.xs.size=0 then Post.exact true (pair x y) m
  else if x.xs.size=0 then Post.exact true (pair y x) m
  else if total x y<UInt64.size then
    if prefer x y then joined x y (pair x y) pol m else joined y x (pair x y) pol m
  else Post.exact false (pair x y) m

end ViveProofs.Libraries.BinaryHeap.Append
