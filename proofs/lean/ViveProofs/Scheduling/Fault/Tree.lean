-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Fault.Advance
import Vive.Core.Reference.Interleaving.HostState

/-! Trace a failure through the branch selected by the actual scheduler
    tick. A parked caller or sibling can carry a prior failure while
    another branch runs. At propagation the chosen fault already has
    an origin in the history. -/
namespace ViveProofs.Scheduling.Fault
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling (Runner Stepper stock driven Branch Side Action action operation turn)

/-- Label a fault at the worker selected by the path used by Hosted.focus. -/
def faultAt (worker : String) : List Bool → Action
  | [] => .fault worker
  | false :: path => .inside .left (faultAt worker path)
  | true :: path => .inside .right (faultAt worker path)

/-- The scheduler sees the worker at this path and actually selects
    its faulting instruction at this tick. -/
def Cause (p : Checked) (tree : Task) (tick : Nat) (memory : Memory) (msg : String) :=
  ∃ path worker, Hosted.focus path tree = some worker ∧
    action tick tree = some (faultAt worker.frame.proc.decl.name path) ∧ Raised p worker memory msg

private theorem Cause.nest {b : Branch} (h : Cause p child (tick/2) m msg) (pick : b.selected tick child) :
    Cause p (b.place child) tick m msg := by
  obtain ⟨path,worker,found,ran,site⟩ := h
  have selected := b.action pick
  rw [ran] at selected
  obtain ⟨parent,fork,cut,side,sib⟩ := b
  cases side
  · exact ⟨false::path,worker,found,selected,site⟩
  · exact ⟨true::path,worker,found,selected,site⟩

private theorem through {b : Branch} (pick : b.selected tick child)
    (parent : Resolved p b.parent.frame b.parent.stack) (sibling : Located p old b.sibling)
    (move : ∀ {next out}, Scheduler.visit f (tick/2) s child = .ok (next,out) →
      Located p (fun msg => old msg ∨ Cause p child (tick/2) m msg) next)
    (ran : Scheduler.visit f tick s (b.place child) = .ok (next,out)) :
    Located p (fun msg => old msg ∨ Cause p (b.place child) tick m msg) next := by
  rw [b.visit pick] at ran
  cases seen : Scheduler.visit f (tick/2) s child with
  | error reason => simp [seen,Except.map] at ran
  | ok state =>
    obtain ⟨after,u⟩ := state
    simp only [seen,Except.map,Branch.nest,Except.ok.injEq,Prod.mk.injEq] at ran
    have live : Located p (fun msg => old msg ∨ Cause p (b.place child) tick m msg) after :=
      (move seen).map (fun _ h => h.imp_right (fun x => x.nest pick))
    have parked := sibling.map (fun msg h => Or.inl (b := Cause p (b.place child) tick m msg) h)
    rw [←ran.1]
    obtain ⟨_,_,_,side,_⟩ := b
    cases side
    · exact .joining parent live parked
    · exact .joining parent parked live

private theorem settle (parent : Resolved p a.frame a.stack) (left : Located p old l) (right : Located p old r)
    (ready : ∀ side, turn tick l r ≠ .child side)
    (ran : Scheduler.visit f tick s (.joining a site cut l r) = .ok (next,out)) :
    Located p old next := by
  rw [Scheduler.visit.eq_def] at ran
  cases left <;> cases right <;> dsimp only at ran
  all_goals first
    | exact (ready _ rfl).elim
    | (cases ran;exact .fault (by assumption))
    | (obtain ⟨_,_,joined⟩ := Result.bind_ok ran;cases joined;exact .active parent)

theorem Located.visit (initial : Located p old tree) (preserve : Preserves p memory f)
    (step : Scheduler.visit f tick state tree = .ok (next,out)) :
    Located p (fun msg => old msg ∨ Cause p tree tick (memory state) msg) next := by
  induction initial generalizing tick next out with
  | active before =>
    apply (preserve before step).map
    intro msg raised
    right
    exact ⟨[],_,rfl,by simp only [action,operation,raised.site,faultAt],raised⟩
  | done => cases step; exact .done
  | fault was => cases step; exact .fault (.inl was)
  | @joining l r a site cut parent left right il ir =>
    cases choice : turn tick l r with
    | child side =>
      cases side
      · exact through (b := ⟨a,site,cut,.left,r⟩) choice parent right il step
      · exact through (b := ⟨a,site,cut,.right,l⟩) choice parent left ir step
    | collect _ _ | propagate _ =>
      exact (settle parent left right (by simp [choice]) step).map (fun _ h => .inl h)

end ViveProofs.Scheduling.Fault
