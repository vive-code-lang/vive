-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Into.Slots
import Vive.Core.Reference.Library.WordDeque.Pop.Reader

/-! Summarize the actual selected pop called by disposal. The
    remaining length decreases before revisiting the same call. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Into
open Adapter

namespace Discard

private def pop (c : Pop.Raw p step proc) : Summary (env false (s := s)) p (entry (env false) proc intake) 0 :=
  ⟨s,popped s,0,⟨c.cost.fixed,0⟩,false,fun x => by
    have run : Returns p x.val.policy c.cost.fixed (Machine.frame proc (step.rawArgs x.val)) x.val.mem
        (step.observed x.val).isSome (step.rawOut x.val) x.val.mem := c.executes x.val
    rw [(returns x).2,←(returns x).1] at run; exact run,by intro h; contradiction⟩

private theorem release (x : Input false) (f : Frame) (h : f.object? i = some (.atom false)) :
    runOp policy ((env false x).slots f) x.val.mem (.releaseEmpty i) =
      .ok ⟨true,(env false x).slots (f.set! i .vacant),x.val.deq.disposed x.val.mem⟩ := by
  have held : liveAt ((env false x).slots f) i = .ok x.val.deq.image.storage := (env false x).held h
  have count : x.val.deq.image.count = 0 := zero x
  rw [Env.put]
  simp [runOp,held,Image.storage,count,Env.value,bind,Except.bind,pure,Except.pure,Ring.disposed]
  rfl

private def reader [DecidableEq Instr] (p : Checked) (s : Bool) : Reader (env false (s := s)) p where
  worker proc f m := do
    if h : f = intake ∧ m = 0 then
      let c ← Pop.raw? p proc step
      return h.1 ▸ h.2 ▸ pop c
    none
  primitive op f m := match s,op,m with
    | false,.releaseEmpty i,0 =>
      if h : f.object? i = some (.atom false) then some ⟨true,f.set! i .vacant,1,fun x => release x f h⟩ else none
    | _,op,m => structured? (values false) op f m

private def checker [DecidableEq Instr] (p : Checked) : Flow.Check scheme p :=
  ⟨[false,true],by intro s; cases s <;> decide,reader p,sound⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  vacant : VacantLocals q 1
  proof : Flow.Proof scheme.invariant p q
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : VacantLocals q 1 then ((checker p).certify? q).map (Certificate.mk h) else none

theorem Certificate.disposes (c : Certificate p q) (r : Request) :
    Returns p r.policy (c.proof.rate*(r.deq.len+1)) (Machine.frame q #[some (owned r.deq)]) r.mem true
      #[none] (r.deq.disposed r.mem) := by
  rw [Machine.frame,entry_vacant_locals c.vacant]
  exact c.proof.runs ⟨_,choose r⟩
end Discard

end Into

end Vive.Core.Reference.Library.WordDeque
