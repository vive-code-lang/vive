-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Storage
import Vive.Core.Reference.Library.Adapter.Structure

/-! Releasing an exhausted owning iterator unwraps its deque.
    On refusal the iterator still owns every remaining resident. -/
namespace Vive.Core.Reference.Library.WordDeque.Into.Release
open Adapter Transfer
private def empty (r : Request Value) := decide (r.deq.len = 0)
def spec (r : Request Value) : Call :=
  let args := #[some (.record [r.deq.owner])]
  if empty r then ⟨args,r.mem,r.policy,0,true,#[none],Empty.freed r⟩
  else ⟨args,r.mem,r.policy,0,false,args,r.mem⟩

private def values (x : Sample empty b) : Env Unit Unit :=
  { scalar _ := 0, object _ := x.val.deq.owner, policy := x.val.policy
    memory i := if i=0 then x.val.mem else Empty.freed x.val }
private abbrev env (x : Sample empty b) := (values x).structured
private def deq : Structured Unit Unit := #[.object (.atom ())]
private def iter : Structured Unit Unit := #[.object (.tuple [.atom ()])]

private def summary (c : Implementation Empty.spec p proc) (b : Bool) :
    Summary (env (b:=b)) p (entry (env (b:=b)) proc deq) 0 :=
  ⟨b,if b then #[.vacant] else deq,if b then 1 else 0,c.cost,false,fun x => by
    have ran := c.executes x.val
    have e : decide (x.val.deq.len=0) = b := x.property
    unfold Empty.spec at ran
    cases b
    · rw [if_neg (of_decide_eq_false e)] at ran; exact ran
    · rw [if_pos (of_decide_eq_true e)] at ran; exact ran,by intro h;contradiction⟩

def paths [DecidableEq Instr] (p : Checked) : Cases spec Bool Unit (Payload Unit Unit) p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := empty
  world _ := env
  pattern b := ⟨iter,b,if b then #[.vacant] else iter,if b then 1 else 0⟩
  meaning b x := by unfold spec;rw [x.property];cases b <;>rfl
  reader b := { primitive := structured? values, worker := fun proc frame m => do
    if h : frame=deq ∧ m=0 then
      let c ← Empty.read? p proc
      return h.1 ▸ h.2 ▸ summary c b
    none }
end Vive.Core.Reference.Library.WordDeque.Into.Release
