-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Declared
import ViveProofs.Libraries.Resident.Shared

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

open Resident (Storage contents)

/-- A descriptor into the original initialized elements. Only the
    number of elements needs to fit in a word. -/
structure View where
  data : Storage
  first : Nat
  n : Nat
  inside : first + n ≤ data.size
  sized : n < UInt64.size

namespace View

def array (xs : Storage) (fit : xs.size < UInt64.size) : View :=
  ⟨xs,0,xs.size,by simp,fit⟩

def range (v : View) (start len : Nat) := Value.slice v.data (v.first+start) (v.first+start+len)
def value (v : View) := v.range 0 v.n
abbrev slot (v : View) := some v.value
def read (v : View) := shift (contents v.data) v.first

inductive Origin : View → Value → Prop
  | current : Origin v v.value
  | buffer (cap) : Origin (array xs fit) (.reference (.buffer cap xs))

def item? (v : View) (i : Nat) := if i < v.n then ref (v.read i) else none
def range? (v : View) (start len : Nat) := if start+len ≤ v.n then some (v.range start len) else none

abbrev Valid (v : View) (k : StructuralKeys.Plan) := ∀ i, i < v.n → k.Ready (v.read i)

open FrameOccupancy.Composition in
theorem valid [Resources] (d : StructuralKeys.Declared rs use ty plan)
    (typed : ∀ i, i < v.n → Shaped rs (layout rs ty) (v.read i))
    (lengths : ∀ i, i < v.n → plan.Sized (v.read i)) : Valid v plan :=
  fun i h => d.ready (typed i h) (lengths i h)

def elements (v : View) := v.data.toSubarray v.first (v.first+v.n)

theorem size (v : View) : v.elements.size = v.n := by
  simp [elements,Array.toSubarray,Subarray.size,v.inside]
  omega

theorem get (v : View) (i : Nat) : v.elements[i]? = if i < v.n then some (v.read i) else none := by
  by_cases h : i < v.n
  · have bound := v.inside
    have hit : i < v.elements.size := v.size.symm ▸ h
    have available : i+v.first < v.data.size := by omega
    rw [if_pos h,getElem?_pos _ i hit]
    change some (v.elements.get ⟨i,hit⟩) = _
    simp [elements,Subarray.get,Array.toSubarray,bound,read,contents,shift,Nat.add_comm,available]
  · simp [getElem?_neg v.elements i (by rw [v.size]; exact h),h]

theorem project (v : View) (start len : Nat) :
    (Span.project v.elements start len).map (fun s => Value.slice s.array s.start s.stop) = v.range? start len := by
  by_cases good : start+len ≤ v.n
  · have bound := v.inside
    have high : v.first+start+len ≤ v.data.size := by omega
    simp [Span.project,elements,Array.toSubarray,Subarray.size,bound,good,high,range?,range]
    omega
  · simp [Span.project,v.size,good,range?]

end View

end ViveProofs.Libraries.Slices
