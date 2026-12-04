-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.RotateEntry

namespace Vive.Core.Reference.Library.Rearrange

structure Split extends Input where
  middle : UInt64

def Split.region (x : Split) : Rotate.Range := ⟨x.cap,x.first,x.middle,x.stop⟩

def rotate (x : Split) : Adapter.Call :=
  let i := x.first.toNat
  let k := x.middle.toNat
  let j := x.stop.toNat
  ⟨x.region.args x.xs,x.mem,x.policy,j-i,decide (x.region.ordered x.xs.length),
    x.region.args (if x.region.ordered x.xs.length then rotated x.xs i k j else x.xs),x.mem⟩

theorem partition (xs : List α) (left : i ≤ k) (right : k ≤ j) :
    xs.take i ++ between xs i k ++ between xs k j ++ xs.drop j = xs := by
  have suffix : xs.drop j = (xs.drop k).drop (j-k) := by rw [List.drop_drop,Nat.add_sub_of_le right]
  rw [List.append_assoc,suffix,show between xs k j = (xs.drop k).take (j-k) from rfl,List.take_append_drop,divide xs left]

namespace Rotate
open Machine
variable {r : Range} {xs : List Value}

/-- The same closed bound covers the fast path and three calls. -/
theorem Certificate.blocks (h : Certificate p q) (pre a b post : List Value)
    (bound : (pre ++ a ++ b ++ post).length < UInt64.size)
    (left : r.first.toNat = pre.length) (splitAt : r.middle.toNat = pre.length + a.length)
    (right : r.stop.toNat = pre.length + a.length + b.length) :
    Returns p policy (31+6*(a.length+b.length)) (frame q (r.args (pre ++ a ++ b ++ post)))
      m true (r.args (pre ++ b ++ a ++ post)) m := by
  let xs := pre ++ a ++ b ++ post
  have ordered : r.ordered xs.length := by simp only [Range.ordered,left,right,splitAt,xs,List.length_append]; omega
  by_cases skip : r.empty
  · have same : pre ++ b ++ a ++ post = xs := by
      cases skip with
      | inl e =>
        have : a = [] := List.length_eq_zero_iff.mp (by rw [e] at left; omega)
        simp [xs,this]
      | inr e =>
        have : b = [] := List.length_eq_zero_iff.mp (by rw [e] at splitAt; omega)
        simp [xs,this]
    rw [same]
    exact (h.skip bound ordered skip).extend (by omega)
  · have tail := h.calls (policy := policy) (m := m) (n := word xs.length.toUInt64)
      pre a b post bound left splitAt right
    have init := h.enter (policy := policy) (m := m) (n := cost a.length b.length) bound ordered skip
    exact (tail.before init).extend (by have := cost_bound a.length b.length; omega)

theorem Certificate.accepts (h : Certificate p q) (bound : xs.length < UInt64.size) (inOrder : r.ordered xs.length) :
    Returns p policy (31+6*(r.stop.toNat-r.first.toNat)) (frame q (r.args xs))
      m true (r.args (rotated xs r.first.toNat r.middle.toNat r.stop.toNat)) m := by
  let pre := xs.take r.first.toNat
  let a := between xs r.first.toNat r.middle.toNat
  let b := between xs r.middle.toNat r.stop.toNat
  let post := xs.drop r.stop.toNat
  obtain ⟨left,right,inside⟩ := inOrder
  have xs_ : pre ++ a ++ b ++ post = xs := partition xs left right
  have i : r.first.toNat = pre.length := by simp only [pre,List.length_take]; omega
  have k : r.middle.toNat = pre.length+a.length := by rw [← i,width xs (Nat.le_trans right inside)]; omega
  have j : r.stop.toNat = pre.length+a.length+b.length := by rw [← k,width xs inside]; omega
  have run_ := h.blocks (policy := policy) (m := m) pre a b post (by rw [xs_]; exact bound) i k j
  rw [xs_,show a.length+b.length=r.stop.toNat-r.first.toNat by omega] at run_
  exact run_

theorem Certificate.executes (h : Certificate p q) (x : Split) : (rotate x).runs p q (31+6*(x.stop.toNat-x.first.toNat)) := by
  unfold Adapter.Call.runs rotate
  by_cases valid : x.region.ordered x.xs.length
  · simp only [decide_eq_true valid,if_pos valid]
    exact h.accepts x.fits valid
  · simp only [decide_eq_false valid,if_neg valid]
    exact (h.refuses x.fits valid).extend (by omega)

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation rotate p q) := do
  let cert ← Certificate.read? p q
  return ⟨⟨31,6⟩,cert.executes⟩

end Rotate
end Vive.Core.Reference.Library.Rearrange
