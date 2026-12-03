-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial
import ViveProofs.Concurrency.Serial.Allocation.Schedule
import ViveProofs.HostEntry
import ViveProofs.HostEntry.Separation
import Vive.Compiler.Inspect

/-! Select the observation to compare. A complete-state comparison
    includes bank and protocol results. Comparing ordinary frame
    and memory outcomes also permits a serial host invocation. -/
namespace ViveProofs.HostEntry.Confluence
open Vive.Core Reference Interleaving
open Vive.Compiler
open ViveProofs.Concurrency

theorem input {c : Interference.Certificate src graph name} (bound : Initial graph c.scope.proc.decl values slots m)
    (types : Typing.WellTyped graph name notes) (forms : HostProducts graph.records) : c.input slots m := by
  refine ⟨bound.typed forms types c.scope.resolved,?_⟩
  cases c.plan <;> try trivial
  refine ⟨bound.exclusive,Interference.Occupied.host ?_⟩
  obtain ⟨_,_,rfl⟩ := bound
  rfl

inductive Workers (src : Program) (p : Checked) (name : String) where
  | ordinary (cert : Interference.Certificate src p name)
  | full (cert : Interference.Full.Certificate src p name) (route : p.procs.any Capabilities.usesSchedule ∨ Serial.Allocation.Profile p cert.scope.proc)

def Workers.proc : Workers src p name → CheckedProc
  | .ordinary c | .full c _ => c.scope.proc

theorem Workers.resolved (c : Workers src p name) : p.findProc? name = some c.proc := by
  cases c with
  | ordinary c | full c _ => exact c.scope.resolved

def Workers.input {p : Checked} (w : Workers src p name) (args : Slots) (m : Memory) :=
  match w with
  | .ordinary c => c.input args m
  | .full c _ => FrameOccupancy.Composition.Inputs p.records c.scope.proc.decl args

theorem Workers.accepted {c : Workers src p name} (bound : Initial p c.proc.decl values slots m)
    (types : Typing.WellTyped p name notes) (forms : HostProducts p.records) : c.input slots m := by
  cases c with
  | ordinary c => exact Confluence.input bound types forms
  | full c _ => exact bound.typed forms types c.scope.resolved

theorem Workers.complete (cert : Workers src p name) (valid : cert.input args m)
    (first : (Interference.Source.entry p cfg policy cert.proc args m).run xs = .ok (.returned stop hs bs,w)) :
    let e := Interference.Source.entry p cfg policy cert.proc args m
    ∀ ticks, (∀ {s h b z}, e.run ticks = .ok (.returned s h b,z) → e.time xs ≤ ticks.length) ∧
      (e.time xs ≤ ticks.length → ∃ held banks z, e.run ticks = .ok (.returned stop held banks,z) ∧ z.memory = w.memory) := by
  cases cert with
  | ordinary c => exact c.complete valid first
  | full c _ =>
    have conn := c.connect (cfg := cfg) (policy := policy) (m := m) valid
    exact fun ticks => ⟨fun ran => (conn.result first ran).1 rfl,fun h => ⟨hs,bs,w,conn.run first h,rfl⟩⟩

theorem Workers.closed (c : Workers src p name) : p.procs.all (·.decl.nativeLeaf.isNone) := by
  cases c with
  | ordinary plan | full plan _ => exact plan.closed

theorem Workers.linear (c : Workers src p name) (use_ : ¬p.procs.any Capabilities.usesSchedule) (valid : c.input args m) :
    Serial.Linear (Interference.Source.entry p {} policy c.proc args m) := by
  cases c with
  | ordinary plan => exact Serial.linear (plan.connection valid)
  | full plan profile => exact (profile.resolve_left use_).linear plan.scope.resolved valid.arity (plan.connect valid)

private def workers (p : Checked) (name : String) : Result (Workers (Inspect.declarations p) p name) := do
  if let .ok cert := Interference.Full.certify (Inspect.declarations p) p name then
    if use_ : p.procs.any Capabilities.usesSchedule ∨ Serial.Allocation.Profile p cert.scope.proc then return .full cert use_
  return .ordinary (← Interference.certify (Inspect.declarations p) p name)

structure Selection (p : Checked) (name : String) where
  lowered : Checked
  chosen : lowerKeys p name = .ok lowered
  route : lowered.declineAssembly.procs.any Capabilities.usesSchedule ∨ Serial.replayable lowered.declineAssembly
  typed : ∃ notes, Typing.WellTyped lowered.declineAssembly name notes
  workers : Workers (Inspect.declarations lowered.declineAssembly) lowered.declineAssembly name

def select (p : Checked) (name : String) : Result (Selection p name) :=
  match h : lowerKeys p name with
  | .error why => .error why
  | .ok lowered => do
    let graph := lowered.declineAssembly
    if route : graph.procs.any Capabilities.usesSchedule ∨ Serial.replayable graph then
      let types ← (Typing.certify graph name).mapError reprStr
      let workers ← workers graph name
      return ⟨lowered,h,route,⟨types.val,types.property⟩,workers⟩
    throw "the serial entry lacks a replayable dispatch site"

end ViveProofs.HostEntry.Confluence
