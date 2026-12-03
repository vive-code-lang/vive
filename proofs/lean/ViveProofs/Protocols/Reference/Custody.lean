-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Reference.History

/-! The transaction represented by a grant has exactly one owner or
    one settlement receipt at every mixed scheduler prefix. This
    includes a stopped task and a task suspended at a join. -/
namespace ViveProofs.Protocols.Reference

open Vive
open Core.Reference.Interleaving.Authority
open Core.Reference.Scheduler (Task Saved)
open Runtime.Service (Grants)
variable {id : Nat} {p : Core.Checked} {plan : Plan p}

def parked (frames : List Saved) : List Nat := frames.flatMap (live ·.held)

/-- A suspended join parks the outer call frames. The children have
    the grants formerly held by the current activation. -/
def owners : Task → List Nat
  | .active a => live a.held ++ parked a.saved
  | .returned _ x _ => live x
  | .joining a _ _ left right => (owners left ++ owners right) ++ parked a.saved

private theorem stack_accounts (stack : Stack plan id g base root d q ks ss cursor)
    (local_ : accounts id d.2.2 ids g.2.2) : accounts id base.2.2 (ids ++ parked ss) g.2.2 := by
  induction stack generalizing ids with
  | root => simpa [parked] using local_
  | call _ _ split frame _ ih =>
    have joined := ih (merge_accounts split.2.2 local_ (local_accounts frame.fit.2.2))
    simpa [parked,List.append_assoc] using joined

theorem task_accounts (ready : Ready plan id g d q t cursor) (aware : FaultAware plan) :
    accounts id d.2.2 (owners t) g.2.2 := by
  induction ready with
  | active stack point =>
    obtain ⟨_,held,_⟩ := point.state
    exact stack_accounts stack (local_accounts held.fit.2.2)
  | done held => exact local_accounts held.fit.2.2
  | fault unwind => exact local_accounts (unwind aware).2.fit.2.2
  | joining _ stack split _ _ _ il ir =>
    exact stack_accounts stack (merge_accounts split.2.2 il ir)

/-- The presence of a receipt removes the last live handle. Cancellation
    can leave a handle pending while a delivered attempt is reconciled.
    The same accounting holds while other workers are running. -/
structure Custody (grants : Grants) (id : Nat) (events : List Mark) (task : Task)
    (g : Standard.Shared 3) extends Snapshot grants id events task g where
  balance : owners task ++ g.2.2.receipts.map Resource.Receipt.id = if grants.transaction then [id] else []
  mandatory : grants.transaction ∨ grants.publication → NoFault task
  stopped : ∀ {stop x banks}, task = .returned stop x banks →
    Retired grants id x g ∧ (grants.transaction → Complete id events)

theorem custody (plan : Plan p) (aware : FaultAware plan) (entry : Compiler.Service.entry p = .ok (q,g))
    (path : Path p (boot q args g mem id).1 (boot q args g mem id).2 cmds t w) :
    Custody g id (journal cmds) t w.protocols := by
  have snapshot := mixed_history plan entry path
  have e := entry_spec entry
  obtain ⟨ready,trace,_⟩ := after_path plan e.member e.fresh mem args id path
  refine ⟨snapshot,?_,fun must => ready.mandatory aware must.symm,?_⟩
  · have owned := task_accounts ready aware
    cases grant : g.transaction <;> simp [accounts,Grants.territory,Runtime.Service.granted,grant] at owned
    · have seen := snapshot.seen
      rw [snapshot.absent grant] at seen
      have empty : w.protocols.2.2 = {} := by
        generalize w.protocols.2.2 = store at seen ⊢
        cases seen; rfl
      simp [owned,empty]
    · exact owned
  · intro stop x banks returned
    rw [returned] at ready
    have fin := e.stopped aware ready trace.world
    refine ⟨fin,fun grant => snapshot.seen.complete ?_⟩
    simpa only [grant,↓reduceIte] using fin.transaction

end ViveProofs.Protocols.Reference
