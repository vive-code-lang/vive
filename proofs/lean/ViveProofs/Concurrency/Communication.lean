-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.States
import Vive.Core.Reference.Interleaving.Authority.Check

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

structure Plan (src : Program) (graph : Checked) (name : String) where
  scope : Hosted.Certificate src graph name
  ready : Runnable.Certificate src graph scope.proc scope.frame.names
  closed : graph.procs.all (·.decl.nativeLeaf.isNone)
  network : Covered graph scope.proc

def plan (src : Program) (p : Checked) (name : String) : Result (Plan src p name) := do
  if closed : p.procs.all (·.decl.nativeLeaf.isNone) then
    let scope ← (Hosted.certify src p name).mapError reprStr
    let network ← Waiting.Network.certify p scope.proc
    let grants ← (Authority.certify p).mapError reprStr
    let ready ← (Runnable.certify src p name scope.proc scope.frame.names scope.resolved grants).mapError reprStr
    return ⟨scope,ready,closed,network⟩
  throw "the graph has native providers"

structure Certificate (src : Program) (graph : Checked) (name : String) extends Plan src graph name where
  squares : network.states.all (compatible graph)

def certify (src : Program) (p : Checked) (name : String) : Result (Certificate src p name) := do
  let c ← plan src p name
  if squares : c.network.states.all (compatible p) then return ⟨c,squares⟩
  throw "the network admits a pair of worker actions without a commutation proof"

theorem Certificate.connection (cert : Certificate src p name) (typed : Inputs p.records cert.scope.proc.decl args) :
    Connection (Source.entry p cfg policy cert.scope.proc args m) := by
  obtain ⟨⟨scope,run,closed,network⟩,squares⟩ := cert
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := Hosted.closed) (names := scope.frame.names) closed
  obtain ⟨held,world⟩ := Authority.start run.authority scope.proc run.member (Runnable.grants scope.proc) run.fresh args m 17
  refine ⟨Runnable.ordinary scope run typed answers accepts,?_,?_⟩
  · rintro _ _ ⟨_,seen⟩
    exact ⟨_,_,_,_,(held.run world seen).1⟩
  · rintro _ _ ⟨_,seen⟩
    have here := network.path (t := (Runnable.boot scope.proc args m).1) (w := (Runnable.boot scope.proc args m).2) network.start held world (Authority.Path.stock seen)
    have ready := (held.run world seen).1
    have tree := Confluence.visits (scope := scope) typed seen
    exact ⟨Interference.Full.safe (Routing.activeTree tree),independent (List.all_eq_true.mp squares _ here) (fun focus => located ready tree focus)⟩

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
