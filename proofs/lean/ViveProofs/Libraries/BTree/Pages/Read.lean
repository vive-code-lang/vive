-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Row

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

structure Extent (w : Indices) (a : Nat) : Prop where
  positive : 0 < a
  aligned : a % 20 = 0
  size : a+20 ≤ w.size

theorem Extent.moved (x : Extent w a) (same : w.Same u) : Extent u a :=
  ⟨x.positive,x.aligned,same.size ▸ x.size⟩

def Apart (a b : Nat) := a+20 ≤ b ∨ b+20 ≤ a

theorem Extent.apart (x : Extent w a) (y : Extent w b) (ne : a ≠ b) : Apart a b := by
  have := x.aligned
  have := y.aligned
  unfold Apart
  omega

/-- The first edge of a leaf is the zero marker. Other edge
    cells in recycled leaves need not be initialized. -/
structure Header (w : Indices) (a h n : Nat) extends Extent w a where
  bound : n ≤ 9
  count : w.map a = n
  marker : h=0 → w.map (a+10) = 0

structure Read (w : Indices) (a h : Nat) (r : Row) : Prop where
  key : ∀ i, i < r.count → w.map (a+1+i) = r.key i
  child : ∀ i, i ≤ r.count → h ≠ 0 → w.map (a+10+i) = (r.child i).addr

namespace Read

variable {w u : Indices} {l r : Row} {c : Part}

theorem before (x : Read w a h (l.join k r)) : Read w a h l := by
  refine ⟨fun i low => ?_,fun i low live => ?_⟩
  · rw [x.key i (by simp only [Row.count_join];omega),Row.key_left l low]
  rw [x.child i (by simp only [Row.count_join];omega) live,Row.child_left l low]

theorem middle (x : Read w a h (l.join k r)) : w.map (a+1+l.count) = k := by
  rw [x.key _ (by simp only [Row.count_join];omega),Row.sep]

theorem after (x : Read w a h (l.join k r)) : Read w (a+l.count+1) h r := by
  refine ⟨fun i low => ?_,fun i low live => ?_⟩
  · rw [show a+l.count+1+1+i=a+1+(l.count+1+i) by omega,
      x.key _ (by simp only [Row.count_join];omega),Row.key_right]
  rw [show a+l.count+1+10+i=a+10+(l.count+1+i) by omega,
    x.child _ (by simp only [Row.count_join];omega) live,Row.child_right]

theorem join (left : Read w a h l) (key : w.map (a+1+l.count)=k) (right : Read w (a+l.count+1) h r) :
    Read w a h (l.join k r) := by
  refine ⟨fun i low => ?_,fun i low live => ?_⟩
  · rw [Row.count_join] at low
    by_cases before : i < l.count
    · rw [Row.key_left l before,left.key i before]
    by_cases at_ : i=l.count
    · rw [at_,Row.sep,key]
    let j := i-(l.count+1)
    have pos : i=l.count+1+j := by unfold j;omega
    rw [pos,Row.key_right,show a+1+(l.count+1+j)=a+l.count+1+1+j by omega,right.key _ (by omega)]
  rw [Row.count_join] at low
  by_cases before : i ≤ l.count
  · rw [Row.child_left l before,left.child i before live]
  let j := i-(l.count+1)
  have pos : i=l.count+1+j := by unfold j;omega
  rw [pos,Row.child_right,show a+10+(l.count+1+j)=a+l.count+1+10+j by omega,right.child _ (by omega) live]

theorem moved (x : Read w a h r) (keys : ∀ i, i < r.count → u.map (b+1+i) = w.map (a+1+i))
    (kids : ∀ i, i ≤ r.count → h ≠ 0 → u.map (b+10+i)=w.map (a+10+i)) : Read u b h r :=
  ⟨fun i low => (keys i low).trans (x.key i low),fun i low on => (kids i low on).trans (x.child i low on)⟩

theorem one (x : h ≠ 0 → w.map (a+10) = c.addr) : Read w a h (.one c) := by
  refine ⟨fun i low => ?_,fun i low live => ?_⟩
  · simp [Row.count] at low
  have zero : i=0 := by simpa [Row.count] using low
  subst i
  exact x live

end Read

end ViveProofs.Libraries.BTree.Pages
