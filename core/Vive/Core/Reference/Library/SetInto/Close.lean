-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Dispose

namespace Vive.Core.Reference.Library.SetInto.Close
open Adapter
private def take (b) (c : Implementation (spec .drainNext) p q) :
    Summary (world b) p (entry (world b) q args) 0 :=
  ⟨b,if b then yielded else args,0,c.cost,false,fun x => by
    have moved := c.executes x.val.r
    have h : x.val.r.live=b := x.property
    have le : (spec .drainNext x.val.r).units≤(world b x).units := by
      change x.val.r.units≤(if b then x.val.r.units else x.val.d.cap)
      cases b <;> simp [Request.units,h]
    have run := moved.extend (c.cost.mono le)
    unfold spec at run;rw [h] at run
    cases b <;> exact run,by intro h;contradiction⟩
private def finish (c : Implementation Drain.finish p q) :
    Summary (world false) p (entry (world false) q args) 0 :=
  ⟨true,out,0,c.cost,false,fun x => by
    have run := c.executes x.val
    have h : x.val.r.live=false := x.property
    unfold Drain.finish at run;rw [h] at run
    exact run,by intro h;contradiction⟩
private def calls [DecidableEq Instr] (b : Bool) (p : Checked) : Summarize (world b) p :=
  fun q f m => do
  if h : f=args ∧ m=0 then
    if let some c := SetInto.certify? .drainNext p q then return h.1 ▸ h.2 ▸ take b c
    if e : b=false then
      let c ← Finish.certify? p q
      return h.1 ▸ h.2 ▸ e ▸ finish c
  none
private def reader [DecidableEq Instr] (p : Checked) (b : Bool) : Reader (world b) p where
  worker := calls b p
  primitive op s m := match op with
    | .drop i => if h : s.object? i=some .key ∧ m=0 then
        some ⟨true,s.set! i .vacant,1,fun x => by
          have src : liveAt ((world b x).slots s) i=.ok x.val.r.item := (world b x).held h.1
          simp only [runOp,src,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩ else none
    | _ => none
private def checker [DecidableEq Instr] (p : Checked) : Flow.Flexible scheme p :=
  ⟨[false,true],by decide,reader p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 1) (x : Drain) :
    x.close.runs p q ((price c.rate).bound x.units) := by
  have r := c.runs (node x)
  have le : c.rate*scheme.invariant.potential (node x) ≤ (price c.rate).bound x.units := by
    change c.rate*(x.units+1) ≤ c.rate+c.rate*x.units
    rw [Nat.mul_add];omega
  unfold Call.runs;rw [Machine.frame,entry_vacant_locals vac];exact r.extend le
private def loop [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation Drain.close p q) := do
  if vac : VacantLocals q 1 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c vac⟩
  none
private def useLoop (c : Implementation Drain.close p q) : Summary context p (entry context q args) 0 :=
  ⟨true,out,2,c.cost,false,c.executes,by intro h;contradiction⟩
private def worker [DecidableEq Instr] (p : Checked) : Summarize context p := fun q f m => do
  if h : f=args ∧ m=0 then
    let c ← loop p q
    return h.1 ▸ h.2 ▸ useLoop c
  none
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation Drain.close p q) := do
  let check : Reader context p := {worker:=worker p}
  let c ← check.check q args out true (final:=2)
  return ⟨c.cost,c.executes⟩
end Vive.Core.Reference.Library.SetInto.Close
