-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Effects

/-! One round executes six instructions. Its backedge restores
    the invariant with a longer prefix of the same seed. -/
namespace Vive.Core.Reference.Library.BufferRepeat
variable {n : UInt64} {v : Value} {k : Nat} {r : Registers} {m : Memory} {policy : RunPolicy} {p : Checked}

theorem succeeds (loc : q.code[pc]? = some (.step op y no)) (step : runOp policy s m op = .ok ⟨true,t,after⟩) :
    run p policy q m (fuel+1) pc s = run p policy q after fuel y t := Library.step loc step

theorem Worker.round (w : Worker q wordCopy) (small : k < n.toNat) :
    run p policy q m (fuel+6) 4 (active n v k r) = run p policy q m fuel 4 (active n v (grown n.toNat k) (prepared n k)) := by
  have le := Nat.le_of_lt small
  rw [succeeds (w.site 4) measure,Library.step (w.site 5) (compare le)]
  simp only [small,decide_true,↓reduceIte]
  rw [succeeds (w.site 6) distance,succeeds (w.site 7) limit,succeeds (w.site 8) (restore le),Library.jump (w.site 9)]

theorem Worker.complete (w : Worker q wordCopy) :
    run p policy q m 3 4 (active n v n.toNat r) = .ok (.returned true (active n v n.toNat (measured n.toNat r)),m) := by
  rw [succeeds (w.site 4) measure,Library.step (w.site 5) (compare (Nat.le_refl _))]
  simp only [Nat.lt_irrefl,decide_false,Bool.false_eq_true,↓reduceIte]
  rw [Library.ret (w.site 10)]

theorem Worker.loop {k : Nat} {r : Registers} (w : Worker q wordCopy) (pos : 0 < k) (le : k ≤ n.toNat) :
    ∃ out, run p policy q m (6*rounds n.toNat k+3) 4 (active n v k r) = .ok (.returned true (active n v n.toNat out),m) := by
  by_cases small : k < n.toNat
  · have more := advance pos small
    have next : 0 < grown n.toNat k := Nat.lt_trans pos more.1
    rw [rounds,dif_pos ⟨pos,small⟩,Nat.mul_succ,w.round small]
    exact Worker.loop w next more.2
  · have eq : k = n.toNat := by omega
    subst k
    rw [rounds,dif_neg (by omega)]
    exact ⟨_,w.complete⟩
termination_by n.toNat-k
decreasing_by omega

end Vive.Core.Reference.Library.BufferRepeat
