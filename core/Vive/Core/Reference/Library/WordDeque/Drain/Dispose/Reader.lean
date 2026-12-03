-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Dispose.Model

/-! The selected discard loop uses checked summaries of the next
    and finish workers. Releasing the survivor owner subtracts
    exactly its original capacity from the held count. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Drain
open Adapter

namespace Dispose
open Read (classify Input live done)

private def closeSummary (c : Close.Worker p proc) : Summary (env false b) p (entry (env false b) proc raw) 0 :=
  ⟨!b,returned b,0,c.cost,false,fun x => by
    have run := c.executes x.val
    change Returns p x.val.policy (c.cost.bound x.val.d.cost) (Machine.frame proc (Close.params x.val.d))
      x.val.mem (decide (¬x.val.d.active)) (Close.result x.val) x.val.mem at run
    rw [←(close x).1,(close x).2] at run; exact run,by intro h; contradiction⟩

private def nextSummary (c : Implementation (advanceRaw .front) p proc) :
    Summary (env false b) p (entry (env false b) proc raw) 0 :=
  ⟨b,step b,0,⟨c.cost.fixed,0⟩,false,fun x => by
    have run : Returns p x.val.policy c.cost.fixed (Machine.frame proc (Close.params x.val.d))
      x.val.mem (advanceRaw .front x.val).ok (advanceRaw .front x.val).out x.val.mem := c.executes x.val
    rw [←(get x).1,(get x).2] at run
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]; exact run,by intro h; contradiction⟩

def closing [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (env false b) p := fun proc f m => do
  if h : f = raw ∧ m = 0 then
    let c ← Close.raw? p proc
    return h.1 ▸ h.2 ▸ closeSummary c
  none
private def next [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (env false b) p := fun proc f m => do
  if h : f = raw ∧ m = 0 then
    let c ← Read.next? p proc .front true
    return h.1 ▸ h.2 ▸ nextSummary c
  none

private theorem release (x : Input b) (f : Frame) (h : f.object? i = some (.atom .ring)) :
    runOp policy ((env false b x).slots f) x.val.mem (.drop i) =
      .ok ⟨true,(env false b x).slots (f.set! i .vacant),releaseMem x.val⟩ := by
  have slot : liveAt ((env false b x).slots f) i = .ok x.val.d.finish.owner := (env false b x).held h
  have cap := x.val.valid.result.2.2
  simp only [runOp,slot,Ring.release,Ring.disposed,cap,Env.put,Env.value,bind,Except.bind,pure,Except.pure]; rfl

private def reader [DecidableEq Instr] (p : Checked) (b : Bool) : Reader (env false b) p where
  worker proc f m := next p b proc f m <|> closing p b proc f m
  primitive op f m := match op,m with
    | .drop i,0 =>
      if h : f.object? i = some (.atom .ring) then
        some ⟨true,f.set! i .vacant,1,fun x => release x f h⟩ else none
    | _,_ => none

private def check [DecidableEq Instr] (p : Checked) (keep : Bool) : Flow.Check (scheme keep) p :=
  ⟨[false,true],by intro s; cases s <;> decide,reader p,sound keep⟩

private theorem disposes (h : VacantLocals proc 2) (c : Flow.Proof (scheme false).invariant p proc) (r : Context) :
    Returns p r.policy (c.rate*(releaseCost r.d+1)) (Machine.frame proc #[some r.d.owner]) r.mem true
      #[none] (releaseMem r) := by
  rw [Machine.frame,entry_vacant_locals h]
  exact c.runs ⟨_,choose r⟩

private def summary (h : VacantLocals proc 2) (c : Flow.Proof (scheme false).invariant p proc) :
    Summary (env true b) p (entry (env true b) proc receive) 0 :=
  ⟨true,#[.vacant],1,⟨c.rate,c.rate⟩,false,fun x => by
    have run := disposes h c x.val
    rw [Nat.mul_succ,Nat.add_comm] at run; exact run,by intro h; contradiction⟩

def disposal [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (env true b) p := fun proc f m => do
  if h : f = receive ∧ m = 0 ∧ VacantLocals proc 2 then
    let c ← (check p false).certify? proc
    return h.1 ▸ h.2.1 ▸ summary h.2.2 c
  none

private def recovers (h : VacantLocals proc 1) (c : Flow.Proof (scheme true).invariant p proc) :
    Implementation closeAll p proc where
  cost := ⟨c.rate,c.rate⟩
  executes r := by
    change Returns p r.policy (c.rate+c.rate*releaseCost r.d) (Machine.frame proc (Close.params r.d))
      r.mem true (out true r) r.mem
    rw [Machine.frame,entry_vacant_locals h,Nat.add_comm,←Nat.mul_succ]
    exact c.runs ⟨_,choose r⟩
def closeAll? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Implementation closeAll p proc) :=
  if h : VacantLocals proc 1 then ((check p true).certify? proc).map (recovers h) else none

end Dispose

end Drain

end Vive.Core.Reference.Library.WordDeque
