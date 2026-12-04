-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Partition
import Vive.Core.Reference.Interleaving.Authority.Check

/-! # Confluence from certified worker isolation

    Check a selected root once. For each typed invocation satisfying the
    plan's input conditions, compare a completed execution to any other
    selector sequence with the same external decisions. The comparison
    includes the complete final store and the exact number of turns
    needed to return. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open FrameOccupancy.Composition (Inputs)

inductive Plan (p : Checked) (names : List String) (profile : Bool := inventory p (fun _ => bounded)) where
  | shared (ok : inventory p (fun _ => readOnly))
  | independent (allowed : inventory p allowed) (jobs : gates p false)
  | partitioned (ok : profile) (jobs : gates p true)
      (grants : Hosted.permissions p names) (slices : Hosted.Partitions p names)

def Plan.input {p : Checked} (q : CheckedProc) (args : Slots) (_ : Memory) : Plan p names profile → Prop
  | .partitioned .. => Hosted.ExclusiveArgs p.records q args
  | _ => True

def Plan.unrestricted (q : CheckedProc) : Plan p names profile → Bool
  | .partitioned .. => isolatedInput q
  | _ => true

theorem Plan.any_memory (ok : Plan.unrestricted q plan) : Plan.input q args mem plan := by
  cases plan <;> first | trivial | exact isolatedArgs ok

def plan? (scope : Hosted.Certificate src p name) (profile : Bool := inventory p (fun _ => bounded)) :
    Result (Plan p scope.frame.names profile) := do
  if reads : inventory p (fun _ => readOnly) then return .shared reads
  if fits : inventory p allowed ∧ gates p false then return .independent fits.1 fits.2
  if fits : profile ∧ gates p true ∧ Hosted.permissions p scope.frame.names then
    let parts ← (Hosted.divide scope).mapError reprStr
    return .partitioned fits.1 fits.2.1 fits.2.2 parts
  throw "the concurrently reachable instructions lack a commutation proof"

structure Certificate (source : Program) (p : Checked) (name : String) where
  scope : Hosted.Certificate source p name
  runnable : Runnable.Certificate source p scope.proc scope.frame.names
  closed : p.procs.all (·.decl.nativeLeaf.isNone)
  plan : Plan p scope.frame.names

def certify (source : Program) (p : Checked) (name : String) : Result (Certificate source p name) := do
  if closed : p.procs.all (·.decl.nativeLeaf.isNone) then
    let scope ← (Hosted.certify source p name).mapError reprStr
    let plan ← plan? scope
    let cuts ← (Authority.certify p).mapError reprStr
    let runnable ← (Runnable.certify source p name scope.proc scope.frame.names scope.resolved cuts).mapError reprStr
    return ⟨scope,runnable,closed,plan⟩
  throw "the graph has native providers"

def Certificate.input {p : Checked} (c : Certificate source p name) (args : Slots) (m : Memory) :=
  Inputs p.records c.scope.proc.decl args ∧ c.plan.input c.scope.proc args m

theorem Certificate.connection (c : Certificate source p name) (argsOk : c.input args m) :
    Connection (Source.entry p cfg policy c.scope.proc args m) := by
  obtain ⟨scope,runnable,closed,plan⟩ := c
  obtain ⟨typed,other⟩ := argsOk
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := Hosted.closed) (names := scope.frame.names) closed
  have progress : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true) :=
    Runnable.ordinary scope runnable typed answers accepts
  cases plan with
  | shared check => exact reading check typed progress
  | independent data jobs => exact paired data jobs typed progress
  | partitioned data jobs grants split => exact partitioned data jobs grants split typed other progress

/-- Every tick list of sufficient length realizes the same terminal
    result and the same memory. All shorter prefixes are still live. -/
theorem Certificate.complete (c : Certificate source p name) (valid : c.input args m)
    (first : (Source.entry p cfg policy c.scope.proc args m).run xs = .ok (.returned stop hs bs,w)) :
    let e := Source.entry p cfg policy c.scope.proc args m
    ∀ ticks, (∀ {s h b z}, e.run ticks = .ok (.returned s h b,z) → e.time xs ≤ ticks.length) ∧
      (e.time xs ≤ ticks.length → ∃ held banks z, e.run ticks = .ok (.returned stop held banks,z) ∧ z.memory = w.memory) := by
  have conn := c.connection (policy := policy) (cfg := cfg) valid
  exact fun ticks => ⟨fun ran => (conn.result first ran).1 rfl,conn.run first⟩

theorem Certificate.execute (c : Certificate source p name) (valid : c.input args m)
    (first : (Source.entry p cfg policy c.scope.proc args m).run xs = .ok (.returned stop hs bs,w))
    (enough : (Source.entry p cfg policy c.scope.proc args m).time xs ≤ fuel) :
    ∃ out, Scheduler.execute p c.scope.proc args (Runnable.grants c.scope.proc) cfg policy fuel m = .ok out ∧
      out.stop = stop ∧ out.memory = w.memory := by
  obtain ⟨_,_,_,run,mem⟩ := (c.complete valid first (List.range fuel)).2 (by simpa using enough)
  exact ⟨_,Schedule.executed_iff.mpr ⟨_,_,_,_,run,rfl⟩,rfl,mem⟩

end ViveProofs.Concurrency.Interference
