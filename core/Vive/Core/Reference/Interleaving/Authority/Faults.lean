-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Service

/-! A fault-aware grant plan explains explicit faults and forbids them
    in either worker of a pending join. A service holding a mandatory
    publication or transaction therefore has no faulted task at any
    successful prefix. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (Grants)
variable {id : Nat} {p : Checked} {plan : Plan p}

def NoFault : Task → Prop
  | .active _ | .returned (.returned ..) .. => True
  | .returned (.fault _) .. => False
  | .joining _ _ _ l r => NoFault l ∧ NoFault r

theorem Ready.noFault (h : Ready plan id g d q t cursor) (aware : FaultAware plan)
    (safe : q.decl.name ∉ plan.faulty ∨ d.2.1 ≠ none ∨ d.2.2 ≠ none) : NoFault t := by
  induction h with
  | active | done => trivial
  | fault bad =>
    obtain ⟨claimed,held⟩ := bad aware
    rcases safe with call | pub | txn
    · exact call claimed
    · exact pub held.absent.1
    · exact txn held.absent.2.1
  | joining _ _ _ join _ _ il ir =>
    obtain ⟨left,right⟩ := join.ordinary aware
    exact ⟨il (.inl left),ir (.inl right)⟩

theorem Ready.mandatory {grants : Grants} (h : Ready plan id g grants.territory q t cursor) (aware : FaultAware plan)
    (must : grants.publication ∨ grants.transaction) : NoFault t := by
  apply h.noFault aware
  right
  rcases must with pub | txn
  · left; simp [Grants.territory, Runtime.Service.granted, pub]
  · right; simp [Grants.territory, Runtime.Service.granted, txn]

private theorem terminal_bare {grants : Grants} (h : Held id grants.territory bare x g cursor) :
    grants.terminal bare := by
  obtain ⟨pub,txn,_⟩ := h.absent
  have a : grants.publication = false := by
    cases eq : grants.publication <;> simp [Grants.territory, Runtime.Service.granted, eq] at pub ⊢
  have b : grants.transaction = false := by
    cases eq : grants.transaction <;> simp [Grants.territory, Runtime.Service.granted, eq] at txn ⊢
  simp [Grants.terminal, bare, IR.Grants.model, a, b, Runtime.Service.granted]

/-- All stops retire the grants. An explicit fault is possible only
    after the current and parked grant contexts are empty. -/
theorem Entry.stopped (entry : Entry p q grants name) (aware : FaultAware plan)
    (ready : Ready plan id g grants.territory q (.returned stop x banks) cursor)
    (world : (model id).world g) : Retired grants id x g := by
  cases stop with
  | returned => exact entry.retired ready world
  | fault =>
    have held := (ready.faulted aware).2
    exact Model.Scheduler.returned held.fit world (terminal_bare held) (by simp [held.rows,System.born])

theorem service_stop (plan : Plan p) (aware : FaultAware plan) (entry : Compiler.Service.entry p name = .ok (q,grants))
    (ran : Scheduler.execute p q args grants cfg policy fuel memory = .ok out) :
    Retired grants 17 out.held out.protocols ∧
      (grants.publication ∨ grants.transaction → ∃ ok slots, out.stop = .returned ok slots) := by
  have e := entry_spec entry
  obtain ⟨_,_,_,_,_,ready,trace⟩ := executed plan e.member e.fresh ran
  refine ⟨e.stopped aware ready trace.world, fun must => ?_⟩
  have safe := ready.mandatory aware must
  cases h : out.stop with
  | returned ok slots => exact ⟨ok,slots,rfl⟩
  | fault => rw [h] at safe; contradiction

end Vive.Core.Reference.Interleaving.Authority
