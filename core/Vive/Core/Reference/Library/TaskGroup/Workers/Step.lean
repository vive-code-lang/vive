-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Retire

/-! Compose two checked subtrees on launch or resume one lane on
    refusal, always returning the original handles to the caller. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Claim (Request)
open Dialogue (Env Guarantees)
open Provider (Oracle)
variable {oracle : Oracle σ} {load : σ → Store} {s : Scope} {r : Request} {e : Env}
  (l : Linked source p q) (ports : Ports p oracle load s.id.queue s.element)
  (ty : l.element = s.element) (valid : l.valid r)

include ports ty valid

theorem Linked.launch (values : First s r.pool count 2 e) (policy : e.policy = r.policy)
    (memory : e.mem = r.memory) (ready : s.forked.ready load r.original c h)
    (left_ : Dispatch l oracle load (half count)) (right_ : Dispatch l oracle load (count-half count)) :
    Guarantees p oracle l.bindings.launch e h (ResultOf s load l.act r c count) := by
  apply Guarantees.branch
  split
  · apply Guarantees.call
    intro reply m k ran
    rw [values.left,policy,memory] at ran
    obtain ⟨⟨slots,rfl,seen⟩,xs,t,d,trace,end_,after,rfl⟩ := left_ (s := s.forked) ports ty valid ready ran
    rw [values.left]
    refine ⟨true,slots,rfl,keepProfile (expected := actual s r.pool (half count)) seen,?_⟩
    apply Guarantees.call
    intro reply m k ran
    have config : (e.bind slots t.memory).policy = t.policy := policy.trans trace.shape.2.2.1.symm
    have pool := trace.shape.2.1
    rw [values.bind.right,←pool,config] at ran
    obtain ⟨⟨raw,rfl,seen⟩,done_⟩ := right_ (s := s.forked) (r := t) ports ty (inherits trace valid) after ran
    rw [values.bind.right,←pool]
    exact ⟨true,raw,rfl,keepProfile (expected := actual s t.pool (count-half count)) seen,
      l.joined ports values.bind.bind (done_.after trace)⟩
  · exact l.refused ports ty valid values policy memory ready

theorem Linked.split (values : First s r.pool count 0 e) (policy : e.policy = r.policy)
    (memory : e.mem = r.memory) (ready : s.ready load r.original c h)
    (smaller : ∀ n : UInt64, n.toNat < count.toNat → Dispatch l oracle load n) :
    Guarantees p oracle l.bindings.script e h (ResultOf s load l.act r c count) := by
  apply Guarantees.branch
  rw [values.positive]
  split
  · rename_i many
    obtain ⟨_,left_,_,right_,_⟩ := split_count (of_decide_eq_true many)
    apply Guarantees.call
    intro reply m k ran
    rw [values.copyShare] at ran ⊢
    obtain ⟨⟨slots,rfl,seen⟩,shared,rfl⟩ := ports.retain l.clone ready ran
    refine ⟨true,slots,rfl,retainProfile seen,?_⟩
    apply Guarantees.call
    intro reply m k ran
    rw [values.bind.copyToken] at ran ⊢
    obtain ⟨⟨raw,rfl,seen⟩,both,rfl⟩ := l.shareToken.clone ports shared ran
    refine ⟨true,raw,rfl,retainProfile seen,?_⟩
    exact l.launch ports ty valid values.bind.bind policy memory both (smaller _ left_) (smaller _ right_)
  · exact l.fallback ports ty valid ready values policy memory

end Vive.Core.Reference.Library.TaskGroup.Workers
