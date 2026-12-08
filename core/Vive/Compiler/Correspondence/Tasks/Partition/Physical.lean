-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

/-- The empty suffix uses the original address. Its zero length
    keeps it disjoint from the prefix, even at the end of a region. -/
def lower (parent : ByteView) (pivot : Nat) := {parent with length := pivot}
def upper (parent : ByteView) (pivot : Nat) : ByteView :=
  let width := parent.length - pivot
  {parent with length := width,start := if width == 0 then parent.start else parent.start+pivot}

def left (forward : Bool) (parent : ByteView) (pivot : Nat) := if forward then upper parent pivot else lower parent pivot
def right (forward : Bool) (parent : ByteView) (pivot : Nat) := if forward then lower parent pivot else upper parent pivot

theorem cut_lower (valid : pivot ≤ parent.length) : parent.window 0 pivot = some (lower parent pivot) := by
  simp [ByteView.window,lower,Nat.not_lt_of_ge valid]

theorem cut_upper (valid : pivot ≤ parent.length) : parent.window pivot (parent.length-pivot) = some (upper parent pivot) := by
  simp [ByteView.window,upper,Nat.add_sub_of_le valid]

def includes (view : ByteView) (region : ByteRegion) (point : Nat) :=
  view.region = region ∧ view.start ≤ point ∧ point < view.start + view.length

/-- At each physical address the two descriptors are disjoint, and
    together they contain exactly the parent’s byte positions. -/
theorem separate {parent : ByteView} (valid : pivot ≤ parent.length) :
    (includes parent r i ↔ includes (left forward parent pivot) r i ∨ includes (right forward parent pivot) r i) ∧
    ¬ (includes (left forward parent pivot) r i ∧ includes (right forward parent pivot) r i) := by
  by_cases same : parent.region = r <;> cases forward <;> simp [left,right,lower,upper,includes,same] <;> split <;> omega

/-- At each launch the parent gives the current child a window
    and recurses on the complementary part. The final remainder
    belongs to the optional foreground. -/
inductive Parts (forward : Bool) : ByteView → List Nat → List ByteView → ByteView → Prop where
  | end_ : Parts forward root [] [] root
  | child (fits : pivot ≤ root.length) (next : Parts forward (left forward root pivot) pivots views last) :
    Parts forward root (pivot :: pivots) (right forward root pivot :: views) last

instance : Decidable (includes v r i) := by unfold includes; infer_instance

theorem remainder (valid : pivot ≤ root.length) : (left dir root pivot).length ≤ root.length := by
  cases dir <;> simp [left,upper,lower,valid]

def owns (r : ByteRegion) (i : Nat) (v : ByteView) := decide (includes v r i)

theorem Parts.count (h : Parts dir root pivots views last) :
    (views ++ [last]).countP (owns r i) = if includes root r i then 1 else 0 := by
  induction h with
  | end_ => simp [List.countP_cons,owns]
  | child valid _ ih =>
    have geom := separate (forward := dir) (r := r) (i := i) valid
    rw [List.cons_append,List.countP_cons,ih]
    simp only [owns,decide_eq_true_eq,geom.1]
    split <;> split <;> simp_all

theorem Parts.exhausted (h : Parts dir root pivots views last) (empty : last.length = 0) :
    views.countP (owns r i) = if includes root r i then 1 else 0 := by
  have void : owns r i last = false := by
    unfold owns includes
    simp [empty]
  simpa [List.countP_append,void] using h.count (r := r) (i := i)

end Vive.Compiler.Correspondence.Tasks.Partition
