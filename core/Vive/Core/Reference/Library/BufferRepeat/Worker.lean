-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Fill

/-! The selected buffer.repeat worker first requests exact capacity.
    The ensuing initialization fits even when the count is zero. -/
namespace Vive.Core.Reference.Library.BufferRepeat
variable {n : UInt64} {v : Value} {dst : Option Value} {m : Memory} {policy : RunPolicy} {p : Checked}

def code : List Instr := [
  .step (.init 0 (.reg 1)) 1 4,
  .step (.fillRange 0 none (.reg 1) 2) 2 3,
  .ret true,.step (.drop 0) 4 4,.ret false]

abbrev Worker (q : CheckedProc) := Body q code 0
def worker? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Worker q)) := body? q code 0

def full (n : UInt64) (v : Value) := Value.buffer n.toNat (Array.replicate n.toNat v)
def result (dst : Option Value) (ok : Bool) (n : UInt64) (v : Value) := if ok then some (full n v) else dst
def cost (ok : Bool) := if ok then 3 else 2

theorem cost_bound (ok : Bool) : cost ok ≤ 3 := by cases ok <;> decide

private theorem allocate (req : Reference.request policy m n.toNat = (ok,after)) :
    runOp policy (args dst n v) m (.init 0 (.reg 1)) =
      .ok ⟨ok,if ok then Fill.args n.toNat #[] n v else args dst n v,after⟩ := by
  have qty : readArg (args dst n v) (.reg 1) = .ok n := rfl
  simp only [runOp,qty,req,bind,Except.bind,pure,Except.pure]
  cases ok <;> rfl

theorem Worker.returns (w : Worker q) (req : Reference.request policy m n.toNat = (ok,after)) :
    Returns p policy (cost ok) (Machine.frame q (args dst n v)) m ok (args (result dst ok n v) n v) after := by
  rw [Machine.frame,entry_vacant_locals w.vacant]
  have start := allocate (dst:=dst) (v:=v) req
  cases ok <;> simp only [Bool.false_eq_true,↓reduceIte] at start
  · exact ⟨_,(step (w.site 0) start).trans (ret (w.site 4)),rfl⟩
  · have filled := Fill.append (xs:=#[]) (cap:=n.toNat) (n:=n) (v:=v) (policy:=policy) (m:=after)
    simp [Fill.args] at filled
    exact ⟨_,(step (w.site 0) start).trans ((step (w.site 1) filled).trans (ret (w.site 2))),rfl⟩

theorem Worker.bounded (w : Worker q) :
    let reply := Reference.request policy m n.toNat
    Returns p policy 3 (Machine.frame q (args dst n v)) m reply.1 (args (result dst reply.1 n v) n v) reply.2 :=
  (w.returns rfl).extend (cost_bound _)

end Vive.Core.Reference.Library.BufferRepeat
