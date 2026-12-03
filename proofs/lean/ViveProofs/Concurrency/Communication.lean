-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.States
import Vive.Core.Reference.Interleaving.Agreement

/-! # Order independence of communicating workers

    A finite network certificate resolves the publication history
    and identifies pairs of active instructions. Their enabled
    transitions commute. One completed schedule determines the
    entire terminal task and world under every recurrent selector. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Waiting (Recurrent)
open Waiting.Network (Covered Budget)
open Interference (Source)
open FrameOccupancy.Composition (Inputs)

abbrev Plan := Vive.Core.Reference.Interleaving.Agreement.Strong.Plan

abbrev plan (src : Program) (p : Checked) (name : String) : Result (Plan src p name) :=
  Agreement.Strong.plan src p name

abbrev Certificate := Vive.Core.Reference.Interleaving.Agreement.Strong.Certificate

abbrev certify (src : Program) (p : Checked) (name : String) : Result (Certificate src p name) :=
  Agreement.Strong.certify src p name

structure Snapshot (plan : Plan src p name) (t : Task) (w : World) : Prop where
  here : Waiting.Network.state t w ∈ plan.network.states
  authority : Governed p w t
  safe : Interference.Full.Safe t
  active : ∀ {path a}, Hosted.focus path t = some a → Located p a

theorem Plan.snapshot (c : Plan src p name) (typed : Inputs p.records c.scope.proc.decl args)
    (prior : Interference.Full.Reached (Source.entry p cfg policy c.scope.proc args m) (t,w)) : Snapshot c t w := by
  obtain ⟨scope,run,_,network⟩ := c
  obtain ⟨_,seen⟩ := prior
  obtain ⟨held,world⟩ := Authority.start run.authority scope.proc run.member (Runnable.grants scope.proc) run.fresh args m 17
  have here := network.path (t := (Runnable.boot scope.proc args m).1) (w := (Runnable.boot scope.proc args m).2) network.start held world (Authority.Path.stock seen)
  have ready := (held.run world seen).1
  have tree := Confluence.visits (scope := scope) typed seen
  exact ⟨here,⟨_,_,_,_,ready⟩,Interference.Full.safe (Routing.activeTree tree),fun focus => located ready tree focus⟩

theorem Plan.connection (plan : Plan src p name) (typed : Inputs p.records plan.scope.proc.decl args)
    (verify : ∀ {t w}, Interference.Full.Reached (Source.entry p cfg policy plan.scope.proc args m) (t,w) →
      compatible p (Waiting.Network.state t w)) :
    Connection (Source.entry p cfg policy plan.scope.proc args m) := by
  refine ⟨Agreement.Strong.Plan.progress plan typed,fun h => (plan.snapshot typed h).authority,?_⟩
  intro _ _ h
  have snap := plan.snapshot typed h
  exact ⟨snap.safe,independent (verify h) snap.active⟩

theorem Certificate.connection (cert : Certificate src p name) (typed : Inputs p.records cert.scope.proc.decl args) :
    Connection (Source.entry p cfg policy cert.scope.proc args m) :=
  Plan.connection cert.toPlan typed (fun prior => List.all_eq_true.mp cert.squares _ (Plan.snapshot cert.toPlan typed prior).here)

def Converges (e : Source) (limit : Nat) :=
  ∃ stop held banks w,
    e.run (List.range limit) = .ok (.returned stop held banks,w) ∧
    (∀ choice, Recurrent choice → ∃ n, e.run ((List.range n).map choice) = .ok (.returned stop held banks,w)) ∧
    (∀ ts, e.run ts = .ok (.returned stop held banks,w) ↔ count e ts = count e (List.range limit)) ∧
    (∀ ts s hs bs z, e.run ts = .ok (.returned s hs bs,z) → (Task.returned s hs bs,z) = (.returned stop held banks,w))

theorem Certificate.converges (cert : Certificate src p name) (budget : Budget cert.network)
    (typed : Inputs p.records cert.scope.proc.decl args) :
    Converges (Source.entry p cfg policy cert.scope.proc args m) budget.fuel := by
  have conn := cert.connection (cfg := cfg) (policy := policy) (m := m) typed
  obtain ⟨out,ok⟩ := budget.execute cert.ready conn.progress (Nat.le_refl _)
  obtain ⟨s,h,b,w,first,_⟩ := Schedule.executed_iff.mp ok
  exact ⟨s,h,b,w,first,fun _ fairness => conn.fair first fairness,fun _ => conn.completed first,
    fun _ _ _ _ _ ran => (conn.unique first ran).2⟩

end ViveProofs.Concurrency.Communication
