-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Completion

/-! Return a borrowed queue share and token before continuing.
    Both launch refusal and a completed join use these releases. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Claim (Request)
open Dialogue (Env Guarantees)
open Provider (Oracle)
variable {oracle : Oracle σ} {load : σ → Store} {s : Scope} {r : Request} {e : Env}
  (l : Linked source p q) (ports : Ports p oracle load s.id.queue s.element)

include ports

theorem Linked.retire (values : First s pool count i e) (ready : s.forked.ready load jobs c h)
    (rest : ∀ e' k, First s pool count (i+2) e' → e'.policy = e.policy → e'.mem = e.mem → s.ready load jobs c k →
      Guarantees p oracle tail e' k post) :
    Guarantees p oracle (l.bindings.retire i tail) e h post := by
  apply Guarantees.call
  intro reply m k ran
  rw [values.dropToken] at ran
  obtain ⟨⟨slots,rfl,tok⟩,share_,rfl⟩ := l.dropToken.release (s := s.lent) ports ready ran
  refine ⟨true,slots,rfl,releaseProfile tok,?_⟩
  apply Guarantees.call
  intro reply m k ran
  rw [values.bind.dropShare] at ran
  obtain ⟨⟨raw,rfl,share⟩,ready_,rfl⟩ := ports.release l.release share_ ran
  exact ⟨true,raw,rfl,releaseProfile share,rest _ _ values.bind.bind rfl rfl ready_⟩

theorem Linked.refused (ty : l.element = s.element) (valid : l.valid r)
    (values : First s r.pool count i e) (policy : e.policy = r.policy) (memory : e.mem = r.memory)
    (ready : s.forked.ready load r.original c h) :
    Guarantees p oracle (l.bindings.returned i false) e h (ResultOf s load l.act r c count) := by
  apply l.retire ports values ready
  exact fun _ _ first cfg mem state => l.fallback ports ty valid state first (cfg.trans policy) (mem.trans memory)

theorem Linked.joined (values : First s r.pool count i e) (done_ : Completed s.forked load l.act r c e.mem h) :
    Guarantees p oracle (l.bindings.returned i true) e h (ResultOf s load l.act r c count) := by
  obtain ⟨xs,t,d,path,end_,ready,mem⟩ := done_
  apply l.retire ports values ready
  intro e k first _ memory state
  apply Guarantees.done
  rw [first.inputs]
  exact ⟨rfl,xs,t,d,path,end_,state,memory.trans mem⟩

end Vive.Core.Reference.Library.TaskGroup.Workers
