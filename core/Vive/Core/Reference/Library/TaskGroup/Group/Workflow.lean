-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Profiles

/-! The outer group calls four methods. Their public replies
    are sufficient for the body's allocation and recovery
    proof. The dispatcher supplies its own work journal. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open Lane (ReturnsAs)
open Dialogue (Env Guarantees)
open SharedCell.Creation (offered)
variable {l : Linked source p q} {x : Input} {oracle : Oracle σ} {load : σ → Store}

abbrev Linked.scope (l : Linked source p q) (x : Input) (base : Store) (clones : Nat) (id_ : UInt64) :=
  x.scope base clones l.element id_

def Worked (work : Journal α) (s : Scope) (x : Input) (flag : Bool) (stop : Machine.Stop)
    (mem : Memory) (k : σ) (load : σ → Store) :=
  ReturnsAs stop true (Workers.actual s x.pool x.lanes) ∧
  ∃ xs t d, work x.prepared flag xs t d ∧ Lane.ended t d ∧ s.ready load t.original d k ∧
    t.pool = x.pool ∧ t.policy = x.policy ∧ mem = t.memory

structure Workflow (p : Checked) (oracle : Oracle σ) (load : σ → Store)
    (b : Bindings) (ty : Ty) (work : Journal α) (valid : Prop) (x : Input) : Prop where
  queried : ∀ {policy m h stop mem k clones flag}, live x (load h) clones flag →
    b.query.invoke p policy oracle (raw (Cancellation.packed x.token)) m h stop mem k →
    ReturnsAs stop true (checkedArgs x flag) ∧ mem = m ∧ load k = load h
  opened : ∀ {h stop mem k clones flag}, live x (load h) clones flag →
    b.create.invoke p x.policy oracle (SharedCell.Creation.args x.buffer) x.memory h stop mem k →
    Created x ty (load h) clones flag stop mem k load
  recovered : ∀ {base clones id_ jobs flag policy m h stop mem k},
    let s := x.scope base clones ty id_
    s.lent.ready load jobs flag h → b.recover.invoke p policy oracle (Recovery.args s) m h stop mem k →
      stop = .returned true (Recovery.result jobs) ∧ mem = SharedCell.dispose m ∧ load k = s.state .closed flag
  performed : ∀ {base clones id_ flag h stop mem k},
    let s := (x.scope base clones ty id_).lent
    valid → s.ready load x.buffer flag h →
    b.workers.invoke p x.policy oracle (Workers.actual s x.pool x.lanes) x.pending h stop mem k →
      Worked work s x flag stop mem k load

theorem Supply.workflow (given : Supply l x oracle load) :
    Workflow p oracle load l.bindings l.element (Lane.History l.act) (l.valid x.prepared) x where
  queried := given.queried
  opened := given.opened
  recovered := by
    intro base clones id_ jobs flag policy m h stop mem k s state ran
    rw [l.recover.execution l.closes] at ran
    exact ((l.receipt.returns (s := s) (given.ports id_) l.closeType state).mp ran).2
  performed := by
    intro base clones id_ flag h stop mem k s valid state ran
    rw [l.workers.execution l.dispatch.body.local_] at ran
    have self_ : p.findProc? l.workers.proc.decl.name = some l.workers.proc := by
      rw [Provider.Calls.name_of l.workers.selected]; exact l.workers.selected
    obtain ⟨slots,xs,t,d,trace,done_,after,rfl⟩ :=
      l.dispatch.history (s := s) (r := x.prepared) self_ (given.ports id_) l.workerType valid state ran
    exact ⟨slots,xs,t,d,trace,done_,after,trace.shape.2.1,trace.shape.2.2.1,rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Group
