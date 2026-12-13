-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Dispose.Model

/-! Closing a drain drops unread residents from the front before
    closing the gap. Discard calls the same close worker and
    releases the survivor ring using the resulting memory. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Dispose
open Read (classify Input live done)

private def closeSummary (c : Close.Worker α p proc) :
    Summary (env (α:=α) false b) p (entry (env (α:=α) false b) proc raw) 0 :=
  ⟨!b,returned b,0,c.cost,false,fun x => by
    have run := c.executes x.val
    change Returns p x.val.policy (c.cost.bound x.val.d.cost) (Machine.frame proc (Close.params x.val.d))
      x.val.mem (decide (¬x.val.d.active)) (Close.result x.val) x.val.mem at run
    rw [←(close x).1,(close x).2] at run; exact run,by intro h; contradiction⟩

private def nextSummary (c : Implementation (advanceRaw (α:=α) .front) p proc) :
    Summary (env (α:=α) false b) p (entry (env (α:=α) false b) proc raw) 0 :=
  ⟨b,step b,0,⟨c.cost.fixed,0⟩,false,fun x => by
    have run : Returns p x.val.policy c.cost.fixed (Machine.frame proc (Close.params x.val.d))
      x.val.mem (advanceRaw .front x.val).ok (advanceRaw .front x.val).out x.val.mem := c.executes x.val
    rw [←(get x).1,(get x).2] at run
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]; exact run,by intro h; contradiction⟩

def closing [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (env (α:=α) false b) p := fun proc f m => do
  if h : f = raw ∧ m = 0 then
    let c ← Close.raw? p proc
    return h.1 ▸ h.2 ▸ closeSummary c
  none
private def next [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (env (α:=α) false b) p := fun proc f m => do
  if h : f = raw ∧ m = 0 then
    let c ← Read.next? p proc .front true
    return h.1 ▸ h.2 ▸ nextSummary c
  none

private theorem drop (x : Input α b) (f : Frame) (h : f.object? i = some (.atom k)) :
    runOp policy ((env whole b x).slots f) m (.drop i) =
      .ok ⟨true,(env whole b x).slots (f.set! i .vacant),Reference.release ((values whole x).object k) m⟩ := by
  have slot : liveAt ((env whole b x).slots f) i = .ok ((values whole x).object k) := (env whole b x).held h
  simp only [runOp,slot,Env.put,Env.value,bind,Except.bind,pure,Except.pure]

def dropping (whole b : Bool) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) whole b) op f m) :=
  match op,m with
  | .drop i,0 =>
    if h : f.object? i = some (.atom .item) then some ⟨true,f.set! i .vacant,1,fun x => drop x f h⟩ else none
  | .drop i,2 =>
    if h : f.object? i = some (.atom .ring) then some ⟨true,f.set! i .vacant,3,fun x => drop x f h⟩ else none
  | _,_ => none

private def reader [DecidableEq Instr] (p : Checked) (b : Bool) : Reader (env (α:=α) false b) p where
  worker proc f m := next p b proc f m <|> closing p b proc f m
  primitive := dropping false b

private def check [DecidableEq Instr] (p : Checked) : Flow.Check (scheme (α:=α)) p :=
  ⟨[false,true],by intro s; cases s <;> decide,reader p,sound⟩

private def recovers (h : VacantLocals proc 1) (c : Flow.Proof (scheme (α:=α)).invariant p proc) :
    Implementation (closeAll (α:=α)) p proc where
  cost := ⟨c.rate,c.rate⟩
  executes r := by
    change Returns p r.policy (c.rate+c.rate*releaseCost r.d) (Machine.frame proc (Close.params r.d))
      r.mem true (out r) (settled r)
    rw [Machine.frame,entry_vacant_locals h,Nat.add_comm,←Nat.mul_succ]
    exact c.runs ⟨_,choose r⟩
def closeAll? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Implementation (closeAll (α:=α)) p proc) :=
  if h : VacantLocals proc 1 then ((check p).certify? proc).map (recovers h) else none

def disposal [DecidableEq Instr] (p : Checked) (b : Bool) : Summarize (env (α:=α) true b) p := fun proc f m => do
  if h : f = raw ∧ m = 0 then
    let c ← closeAll? (α:=α) p proc
    let run : Summary (env true b) p (entry (env true b) proc raw) 0 :=
      ⟨true,returned false,2,c.cost,false,fun x => c.executes x.val,by intro h; contradiction⟩
    return h.1 ▸ h.2 ▸ run
  none

end Dispose

end Drain

end Vive.Core.Reference.Library.WordDeque
