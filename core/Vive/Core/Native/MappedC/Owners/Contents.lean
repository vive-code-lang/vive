-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Setup

/-! Track still indeterminate words as intervals. Both the initial
zero stores and subsequent element writes subtract their extents
from these intervals. -/
namespace Vive.Core.Native.MappedC.Owners

open Vive.C.Mapped.Owners (Data Setup)
open Vive.C.Owners.Allocation (Store)

structure Contents where
  count : Nat
  holes : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Contents

def contains (r : Nat × Nat) (i : Nat) := r.1 ≤ i ∧ i < r.2
instance : Decidable (contains r i) := by unfold contains; infer_instance

private def interval (lo hi : Nat) := if lo < hi then [(lo,hi)] else []

private def without (r cut : Nat × Nat) :=
  interval r.1 (min r.2 cut.1) ++ interval (max r.1 cut.2) r.2

def cover (p : Contents) (r : Nat × Nat) : Contents := {p with holes := p.holes.flatMap (without · r)}
def store (p : Contents) (i : Nat) := p.cover (i,i+1)
def bare (k : Vive.C.Mapped.Owners.Flavor) (n : Nat) : Contents :=
  ⟨n,if k == .zeroed then [] else interval 0 n⟩

def initialized (p : Contents) (xs : List Store) := xs.foldl (fun a s => a.cover s.range) p
def new (mode : Setup) (n : Nat) : Contents := (bare mode.flavor n).initialized mode.stores

def knows (p : Contents) (i : Nat) := !p.holes.any (fun r => contains r i)
def complete (p : Contents) := p.holes.isEmpty

theorem known {p : Contents} (ok : p.complete) (_inside : i < p.count) : p.knows i := by
  have done_ : p.holes = [] := by simpa [complete] using ok
  simp [knows,done_]

private theorem known_iff : (p : Contents).knows i ↔ ¬∃ r ∈ p.holes,contains r i := by
  simp [knows]

private theorem interval_mem {a b i : Nat} : (∃ z ∈ interval a b,contains z i) ↔ a ≤ i ∧ i < b := by
  by_cases lt : a < b <;> simp [interval,lt,contains]; omega

private theorem except_mem : (∃ z ∈ without r cut,contains z i) ↔ contains r i ∧ ¬contains cut i := by
  simp only [without,List.mem_append,or_and_right,exists_or,interval_mem]
  unfold contains
  omega

theorem prior_known (h : ((p : Contents).cover cut).knows i) (miss : ¬contains cut i) : p.knows i := by
  apply known_iff.mpr
  rintro ⟨r,live,hit⟩
  obtain ⟨z,member,in_⟩ := except_mem.mpr ⟨hit,miss⟩
  exact known_iff.mp h ⟨z,List.mem_flatMap.mpr ⟨r,live,member⟩,in_⟩

theorem bare_known (h : (bare k n).knows i) (lt : i < n) : k = .zeroed := by
  have pos : 0 < n := by omega
  cases k
  · rfl
  · simp [knows,bare,interval,pos,contains,lt] at h

theorem initialized_count (p : Contents) (xs : List Store) : (p.initialized xs).count = p.count := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih (p.cover x.range)

structure Supplied (p : Contents) (data : Data) (words : Array UInt64) : Prop where
  physical : data.size = p.count
  logical : words.size = p.count
  reads : ∀ i, p.knows i → data[i]? = words[i]?.map some

end Contents

end Vive.Core.Native.MappedC.Owners
