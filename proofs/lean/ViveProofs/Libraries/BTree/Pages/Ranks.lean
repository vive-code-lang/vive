-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Window

namespace ViveProofs.Libraries.BTree.Pages

namespace Row

/-- The half-open rank interval belonging to the selected child. -/
def start : Row → Nat → Nat
  | .one _,_ => 0
  | .more _ _ _,0 => 0
  | .more x _ r,i+1 => x.slots.length+1+r.start i

def stop (r : Row) (i : Nat) := r.start i + (r.child i).slots.length

@[simp] theorem first (r : Row) : r.start 0=0 := by cases r <;> rfl

theorem next (r : Row) (low : i < r.count) : r.start (i+1) = r.stop i+1 := by
  induction r generalizing i with
  | one _ => simp [count] at low
  | more c k r ih =>
    cases i with
    | zero => simp [stop,start,child,first]
    | succ i =>
      have step := ih (i:=i) (by simpa [count] using low)
      simp only [stop,start,child] at *
      omega

@[simp] theorem last (r : Row) : r.stop r.count = r.slots.length := by
  induction r <;> simp_all [stop,start,child,slots,count];omega

theorem ordered (r : Row) (low : i < j) (high : j ≤ r.count) : r.stop i < r.start j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [r.next (by omega)]
    by_cases same : i=j
    · subst i;omega
    have prev := ih (by omega) (by omega)
    unfold stop at *
    omega

theorem end_ (r : Row) (live : i ≤ r.count) : r.stop i ≤ r.slots.length := by
  by_cases last : i=r.count
  · simp [last]
  have prev := r.ordered (i:=i) (j:=r.count) (by omega) (by omega)
  have all_ := r.last
  unfold stop at *
  omega

theorem start_left (r : Row) (low : i ≤ r.count) : (r.join k s).start i = r.start i := by
  induction r generalizing i with
  | one _ =>
    have eq : i=0 := by simpa [count] using low
    simp [eq]
  | more c z r ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hi : j ≤ r.count := by simpa [count] using low
      simp only [join,start,ih hi]

theorem start_right (r : Row) : (r.join k s).start (r.count+1+i) = r.slots.length+1+s.start i := by
  induction r with
  | one x => rw [count,show 0+1+i=i+1 by omega];rfl
  | more x y r ih =>
    rw [count,show r.count+1+1+i=(r.count+1+i)+1 by omega]
    simp only [join,start,slots,List.length_append,List.length_cons,ih]
    omega

end Row

namespace Window

variable {r : Row}

theorem child (c : Window) (live : i ≤ r.count) :
    (c.wrap r).child (c.left.count+i) = r.child i := by
  have pre (s : Side) (r : Row) : (s.before r).child (s.count+i) = r.child i := by
    cases s <;> simp [Side.count,Side.before,Row.child_right]
  rw [wrap,pre]
  cases c.right <;> simp [Side.after,Row.child_left r live]

theorem start (c : Window) (live : i ≤ r.count) :
    (c.wrap r).start (c.left.count+i) = c.left.prev.length+r.start i := by
  have pre (s : Side) (r : Row) :
      (s.before r).start (s.count+i) = s.prev.length+r.start i := by
    cases s <;> simp [Side.count,Side.before,Side.prev,Row.start_right]
  rw [wrap,pre]
  cases c.right <;> simp [Side.after,Row.start_left r live]

theorem stop (c : Window) (live : i ≤ r.count) :
    (c.wrap r).stop (c.left.count+i) = c.left.prev.length+r.stop i := by
  rw [Row.stop,Row.stop,c.start live,c.child live,Nat.add_assoc]

end Window

end ViveProofs.Libraries.BTree.Pages
