-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Slots

/-! Compose the six selected invocations on a worker pass. A task
    starts only while the token is clear. Its outcome determines
    both the result tag and the next cancellation state. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Claim (Request)
open SharedCell (restored acquired)
open SharedCell.Edit (unlockProfile lockProfile)
open Dialogue (Env Guarantees)
variable {r : Request} {e : Env} {id : Handles} {free : Value → Bool → σ → Prop}
  {b : Bindings} {oracle : Provider.Oracle σ} {act : Callback}

private theorem accepted (first : e.values (n+5) = id.args r.pool)
    (claim_ : Prefix r.obtained (e.values (n+2))) (share : Prefix (restored id.queue) (e.values (n+1)))
    (result : Prefix (worked ok x) (e.values n)) (answered : Answer act r ok x e.mem) (state : free r.rest (!ok) h) :
    Guarantees p oracle (settleResult n ok) e h (Round id free act r false) := by
  apply Guarantees.done
  rw [assembled first claim_ share result]
  exact .accepted answered state

variable (s : Services b p oracle id free act)
include s

private theorem perform (first : e.values 4 = id.args r.pool) (claim_ : Prefix r.obtained (e.values 1))
    (share : Prefix (restored id.queue) (e.values 0)) (claimed : r.ok) (valid : s.valid r.item)
    (policy : e.policy = r.policy) (mem : e.mem = r.final) (ready : free r.rest false h) :
    Guarantees p oracle b.perform e h (Round id free act r false) := by
  apply Guarantees.call
  intro result m k ran
  rw [removed claim_,policy,mem] at ran
  obtain ⟨ok,v,⟨slots,rfl,see⟩,task,arenas,rfl⟩ := s.work valid ran
  refine ⟨ok,slots,rfl,workProfile see,?_⟩
  have ans : Answer act r ok v m := ⟨claimed,task,arenas⟩
  cases ok
  · apply Guarantees.call
    intro result m' k ran
    rw [kept (n := 5) (e := e.bind slots m) first] at ran ⊢
    obtain ⟨⟨raw,rfl,token⟩,cancelled,rfl⟩ := s.request ready ran
    exact ⟨true,raw,rfl,checkProfile token,accepted (n := 1) first claim_ share see ans cancelled⟩
  · exact accepted (n := 0) first claim_ share see ans ready

private theorem finish_ (queue : Prefix (acquired id.queue r.original) (e.values n))
    (first : e.values (n+1) = id.args r.pool) (mem : e.mem = r.memory)
    (state : s.busy flag h) (why : ended r flag) :
    Guarantees p oracle (b.stop n) e h (Round id free act r flag) := by
  apply Guarantees.call
  intro stop m k ran
  rw [support queue,mem] at ran
  obtain ⟨⟨raw,rfl,see⟩,ready,rfl⟩ := s.unlock state ran
  refine ⟨true,raw,rfl,unlockProfile see,?_⟩
  apply Guarantees.done
  rw [returnedArgs (e := e.bind raw r.memory) (n := n+2) see first]
  exact .finish why ready

private theorem take (queue : Prefix (acquired id.queue r.original) (e.values 1))
    (first : e.values 2 = id.args r.pool) (policy : e.policy = r.policy) (mem : e.mem = r.memory)
    (valid : Accepts s.valid r) (state : s.busy false h) :
    Guarantees p oracle b.take e h (Round id free act r false) := by
  apply Guarantees.call
  intro stop next k ran
  rw [claiming queue first,policy,mem] at ran
  obtain ⟨⟨slots,rfl,see⟩,rfl,rfl⟩ := s.claim r ran
  refine ⟨r.ok,slots,rfl,?_,?_⟩
  · rw [claiming queue first]
    exact claimProfile see
  by_cases got : r.ok
  · rw [if_pos got]
    simp only [Request.outputs,if_pos got] at see
    apply Guarantees.call
    intro stop m k ran
    rw [surrender (e := e.bind slots r.final) queue see] at ran
    obtain ⟨⟨raw,rfl,share⟩,ready,rfl⟩ := s.unlock state ran
    refine ⟨true,raw,rfl,unlockProfile share,?_⟩
    exact perform s first see share got (valid.last got) policy rfl ready
  · rw [if_neg got,Request.final,if_neg got]
    exact finish_ s queue first rfl state (.inr (Bool.eq_false_iff.mpr got))

theorem Services.round (valid : Accepts s.valid r) (ready : free r.original flag h) :
    Guarantees p oracle b.script (initial id r) h (Round id free act r flag) := by
  apply Guarantees.call
  intro result m k ran
  obtain ⟨⟨slots,rfl,queue⟩,held,rfl⟩ := s.lock ready ran
  refine ⟨true,slots,rfl,lockProfile queue,?_⟩
  apply Guarantees.call
  intro result m k ran
  obtain ⟨⟨raw,rfl,see⟩,state,rfl⟩ := s.check held ran
  refine ⟨!flag,raw,rfl,checkProfile see,?_⟩
  cases flag
  · exact take s queue rfl rfl rfl valid state
  · exact finish_ s queue rfl rfl state (.inl rfl)

end Vive.Core.Reference.Library.TaskGroup.Lane
