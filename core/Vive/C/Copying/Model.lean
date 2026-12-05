-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! The runtime copy helpers select a sequence of memcpy calls.
Both pointers in each call have the same offset from their
respective bases. Multiplications use the target size_t width. -/
namespace Vive.C.Copying

inductive Anchor where
  | first | last
  deriving Repr, DecidableEq

inductive Action where
  | all | element | ends (items : Nat)
  deriving Repr, DecidableEq

inductive Compare where
  | gt | ge | eq | bothGt (bytes : Nat)
  deriving Repr, DecidableEq

structure Branch where
  test : Compare
  boundary : Nat
  action : Action
  deriving Repr, DecidableEq

def Branch.takes (r : Branch) (count bytes : Nat) : Bool :=
  match r.test with
  | .gt => count > r.boundary
  | .ge => count ≥ r.boundary
  | .eq => count == r.boundary
  | .bothGt k => count > r.boundary && bytes > k

structure Library where
  ends : List Anchor
  branches : List Branch
  byteWidth : Nat
  deriving Repr, DecidableEq

structure Segment where
  offset : Nat
  width : Nat
  deriving Repr, DecidableEq

def Segment.includes (p : Segment) (i : Nat) := p.offset ≤ i ∧ i < p.offset+p.width
instance : Decidable (Segment.includes p i) := by unfold Segment.includes; infer_instance

def Anchor.segment (n w : Nat) : Anchor → Segment
  | .first => ⟨0,w⟩
  | .last => ⟨n-w,w⟩

def Library.parts (l : Library) (maxSize count elem : Nat) : List Segment :=
  let size := fun k => (k * elem) % (maxSize+1)
  match (l.branches.find? (·.takes count (size count))).map Branch.action with
  | some .all => [⟨0,size count⟩]
  | some .element => [⟨0,elem⟩]
  | some (.ends k) => l.ends.map (Anchor.segment (size count) (size k))
  | none => []

abbrev Bytes (α : Type) := Nat → α

def Segment.write (src dst : Nat) (heap : Bytes α) (p : Segment) : Bytes α := fun i =>
  if dst ≤ i ∧ p.includes (i-dst) then heap (src+(i-dst)) else heap i

def copy (parts : List Segment) (src dst : Nat) (heap : Bytes α) := parts.foldl (Segment.write src dst) heap

def Library.transfer (l : Library) (maxSize count elem src dst : Nat) (heap : Bytes α) :=
  copy (l.parts maxSize count elem) src dst heap

def Library.bytes (l : Library) (maxSize n src dst : Nat) (heap : Bytes α) :=
  l.transfer maxSize n l.byteWidth src dst heap

/-- Label each source byte by its original offset. Accept a whole
    destination word exactly when all eight offsets correspond. -/
def Library.words (l : Library) (maxSize : Nat) (xs : Array UInt64) : Array (Option UInt64) :=
  let src := xs.size * 8
  let labels := l.transfer maxSize xs.size 8 src 0 (fun i => if src ≤ i then some (i-src) else none)
  let complete := fun i => (List.range 8).all fun j => labels (i*8+j) == some (i*8+j)
  xs.mapIdx fun i w => if complete i then some w else none

end Vive.C.Copying
