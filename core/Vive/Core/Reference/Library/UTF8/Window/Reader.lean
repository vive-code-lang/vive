-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Scheme

/-! Certify the actual packet loop including its initial call to
    the packed mask check. At most eight bytes of scalar work
    follow a failed mask test. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
private def checkIn : Frame := #[key input]
private def payload (x : Input k) : Mask.Input :=
  let p := (cur k x).p
  ⟨p.bits,p.mem,p.policy⟩
private theorem accepts_ (x : Input k) (h : (quick,b) ∈ k.route.val.tests) :
    decide (Mask.accepts (payload x).w) = b :=
  (fast_ _).symm.trans (Diagram.test (d := tree k.first) x.property h)

private def check_ (c : Mask.Worker p q) (k : Phase) (b : Bool) (h : (quick,b) ∈ k.route.val.tests) :
    Summary (world k) p (entry (world k) q checkIn) 0 :=
  ⟨b,checkIn,0,⟨c.cost.fixed,0⟩,false,fun x => by
    let y := payload x
    have r : Returns p y.policy c.cost.fixed (Machine.frame q (Mask.args y)) y.mem
      (decide (Mask.accepts y.w)) (Mask.args y) y.mem := c.executes y
    rw [accepts_ x h] at r
    exact r,by intro n; contradiction⟩
private def worker (p : Checked) (k : Phase) : Summarize (world k) p := fun proc f m => do
  if h : f=checkIn ∧ m=0 then
    let c ← Mask.raw? p proc
    if ok : (quick,true) ∈ k.route.val.tests then return h.1 ▸ h.2 ▸ check_ c k true ok
    if bad : (quick,false) ∈ k.route.val.tests then return h.1 ▸ h.2 ▸ check_ c k false bad
  none

private def reader (p : Checked) (k : Phase) : Reader (world k) p :=
  {Formula.reader p (values k.first) (tree k.first) k.route with worker := worker p k}
private def checker (p : Checked) : Flow.Flexible scheme p := ⟨all,covers,reader p,sound⟩
abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q

private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 14) (x : Packet) :
    (spec x).runs p q (c.rate*10) := by
  obtain h := c.runs (entered x)
  have n : scheme.invariant.potential (entered x) ≤ 10 := by change x.limit+1+1 ≤ 10; have := x.le; omega
  have e : scheme.invariant.result (entered x)=outcome x x.result := congrArg (outcome x) (initial x #[])
  unfold Flow.Invariant.run at h; rw [e] at h
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]
  exact h.extend (Nat.mul_le_mul_left _ n)

def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := do
  if v : VacantLocals q 14 then
    let c ← (checker p).certify? q
    return ⟨⟨c.rate*10,0⟩,run c v⟩
  none

end Vive.Core.Reference.Library.UTF8.Window
