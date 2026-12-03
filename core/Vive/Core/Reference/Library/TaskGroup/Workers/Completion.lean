-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Linked

/-! Compose the journals of two completed subtrees. The queue
    reached by the first subtree supplies the second one. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Lane (Accepts Callback History ended ReturnsAs)
open Claim (Request)
open Provider (Oracle)
open Dialogue (Env Guarantees)

theorem inherits (trace : Lane.History act r c xs t d) (valid : Accepts good r) : Accepts good t := by
  intro i v at_
  exact valid i v ((trace.kept (Array.getElem?_eq_some_iff.mp at_).1).symm.trans at_)

def Completed (s : Scope) (load : σ → Store) (act : Callback) (r : Request) (flag : Bool) (m : Memory) (k : σ) :=
  ∃ xs t done_, Lane.History act r flag xs t done_ ∧ ended t done_ ∧ s.ready load t.original done_ k ∧ m = t.memory

theorem Completed.after (trace : Lane.History act r c xs t d) (later : Completed s load act t d mem k) :
    Completed s load act r c mem k := by
  obtain ⟨_,_,_,path,end_⟩ := later
  exact ⟨_,_,_,trace.append path,end_⟩

def ResultOf (s : Scope) (load : σ → Store) (act : Callback) (r : Request) (flag : Bool) (count : UInt64) :
    Dialogue.Post σ := fun stop mem k => stop = .returned true (actual s r.pool count) ∧ Completed s load act r flag mem k

variable {oracle : Oracle σ} {load : σ → Store} {s : Scope} {r : Request} {e : Env}

theorem Linked.fallback (l : Linked source p q) (ports : Ports p oracle load s.id.queue s.element)
    (ty : l.element = s.element) (valid : l.valid r) (ready : s.ready load r.original c h)
    (values : First s r.pool count i e) (policy : e.policy = r.policy) (memory : e.mem = r.memory) :
    Guarantees p oracle (l.bindings.fallback i) e h (ResultOf s load l.act r c count) := by
  apply Guarantees.call
  intro reply m k run
  rw [values.handles,policy,memory,l.method.execution l.plain] at run
  obtain ⟨xs,t,d,trace,done_,after,mem,rfl⟩ := l.lane.history ports ty valid ready run
  rw [values.handles]
  refine ⟨true,_,rfl,keepProfile (expected := s.id.args r.pool) entered,?_⟩
  apply Guarantees.done
  rw [values.bind.inputs]
  exact ⟨rfl,xs,t,d,trace,done_,after,mem⟩

/-- The induction hypothesis at a strictly smaller worker count. -/
def Dispatch (l : Linked source p q) (oracle : Oracle σ) (load : σ → Store) (count : UInt64) :=
  ∀ {s : Scope} {r : Request} {flag h stop mem k}, Ports p oracle load s.id.queue s.element → l.element = s.element →
    l.valid r → s.ready load r.original flag h →
    l.bindings.recurse.invoke p r.policy oracle (actual s r.pool count) r.memory h stop mem k →
      ReturnsAs stop true (actual s r.pool count) ∧ Completed s load l.act r flag mem k

end Vive.Core.Reference.Library.TaskGroup.Workers
