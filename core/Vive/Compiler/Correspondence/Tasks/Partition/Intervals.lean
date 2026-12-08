-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Physical

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

structure Interval where
  start : Nat
  stop : Nat
  deriving DecidableEq

/-- Each launch peels off one endpoint in an address-ordered
    tiling. The foreground receives the remainder when present. -/
inductive Tiles : Bool → Nat → Nat → List Interval → Option Interval → Prop where
  | idle : Tiles dir i i [] none
  | front (fit : lo ≤ hi) : Tiles dir lo hi [] (some ⟨lo,hi⟩)
  | ascending (fit : lo ≤ mid) (rest : Tiles true mid hi jobs front) :
      Tiles true lo hi (⟨lo,mid⟩ :: jobs) front
  | descending (fit : mid ≤ hi) (rest : Tiles false lo mid jobs front) :
      Tiles false lo hi (⟨mid,hi⟩ :: jobs) front

theorem Tiles.ordered {front : Option Interval} (tiles : Tiles dir lo hi jobs front) : lo ≤ hi := by
  induction tiles <;> omega

/-- Prefix removal uses the child’s width relative to the current
    suffix. Suffix removal retains the original base and uses the
    child’s absolute lower endpoint. -/
def threshold (forward : Bool) (i : Interval) := if forward then i.stop - i.start else i.start

/-- Exact length and physical region of an absolute window. Empty
    windows have no observable address and may retain the current
    parent address when a nested cut is empty. -/
structure Represents (base : ByteView) (i : Interval) (s : ByteView) : Prop where
  region : s.region = base.region
  size : s.length = i.stop-i.start
  address : i.start < i.stop → s.start = base.start+i.start

theorem Represents.self (base : ByteView) : Represents base ⟨0,base.length⟩ base := ⟨rfl,rfl,fun _ => rfl⟩

theorem Represents.interval (h : Represents base range view_) (j : Nat) :
    includes view_ base.region (base.start+j) ↔ range.start ≤ j ∧ j < range.stop := by
  obtain ⟨region,size,address⟩ := h
  simp only [includes,region,true_and]
  omega

private theorem represents_both (h : Represents base ⟨lo,hi⟩ v) (lowerBound : lo ≤ mid) (upperBound : mid ≤ hi) :
    mid-lo ≤ v.length ∧ Represents base ⟨lo,mid⟩ (lower v (mid-lo)) ∧ Represents base ⟨mid,hi⟩ (upper v (mid-lo)) := by
  obtain ⟨region,size,start⟩ := h
  dsimp only at size start
  refine ⟨by omega,⟨region,rfl,?_⟩,⟨region,?_,?_⟩⟩
  · simp only [lower]; omega
  · simp only [upper]; omega
  · intro nonempty
    change mid < hi at nonempty
    have here := start (by omega)
    have nz : v.length - (mid-lo) ≠ 0 := by omega
    simp [upper,nz,here]
    omega

inductive Slices (base : ByteView) : List Interval → List ByteView → Prop where
  | nil : Slices base [] []
  | next (head : Represents base i v) (tail : Slices base is vs) : Slices base (i :: is) (v :: vs)

def Remainder (base : ByteView) (v : ByteView) : Option Interval → Prop
  | none => v.length = 0
  | some i => Represents base i v

/-- Relative pivots produce exactly the requested absolute intervals,
    including empty windows and the optional foreground. -/
theorem Tiles.parts (tiles : Tiles dir lo hi intervals foreground) (rep : Represents base ⟨lo,hi⟩ v)
    (origin : dir = false → lo = 0) :
    ∃ windows last,
      Parts dir v (intervals.map (threshold dir)) windows last ∧ Slices base intervals windows ∧
      Remainder base last foreground := by
  induction tiles generalizing v with
  | idle => exact ⟨[],v,.end_,.nil,by simpa [Remainder] using rep.size⟩
  | front _ => exact ⟨[],v,.end_,.nil,rep⟩
  | ascending fit rest ih =>
    obtain ⟨size,first,later⟩ := represents_both rep fit rest.ordered
    obtain ⟨windows,last,split,located,end_⟩ := ih later (by simp)
    exact ⟨_::windows,last,.child size split,.next first located,end_⟩
  | descending fit rest ih =>
    obtain ⟨size,later,first⟩ := represents_both rep rest.ordered fit
    cases origin rfl
    obtain ⟨windows,last,split,located,end_⟩ := ih later (by simp)
    exact ⟨_::windows,last,.child size split,.next first located,end_⟩

end Vive.Compiler.Correspondence.Tasks.Partition
