-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Full.Completion
import ViveProofs.Concurrency.Interference.Full.Calls
import ViveProofs.Concurrency.Interference.Calls
import Vive.Core.Reference.Interleaving.Authority.Check

/-! # Agreement of the complete scheduled outcome

    If one arm of every dispatch works only on its frame, the
    sibling can use shared state, protocol grants and scratch banks.
    All completing schedules agree on bank receipts, allocation
    identities and protocol state, as well as the return and memory. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference Interleaving
open FrameOccupancy.Composition (Inputs)
open Confluence (thread)

private def plausible (p : Checked) (name : String) := (bodies p name).toOption.any (part · (isolated p))

def profile (p : Checked) := eachGate p fun site => plausible p site.left.name || plausible p site.right.name

private theorem side (taken : plausible p name) (seen : Machine.findProc p name = .ok q)
    (tree : Hosted.Visits source p names policy q args t) (act : Hosted.focus branch t = some a) :
    Free (Scheduler.active p cfg policy) a := by
  cases h : bodies p name <;> simp only [plausible,h,Except.toOption,Option.any] at taken
  · contradiction
  · exact isolated.free (part.schedule h seen tree taken (present act))

theorem profile.independent (fit : profile p) (tree : Hosted.Visits source p names policy q args t) :
    Independent (Scheduler.active p cfg policy) w t := by
  induction tree with
  | active | done => trivial
  | joining live site left right l r il ir =>
    refine ⟨il,ir,?_⟩
    intro xs ys a b one two u v n z ls rs
    have active := eachGate.lookup fit live.site.known site
    rcases Bool.or_eq_true_iff.mp active with x | y
    · exact Free.commutes (side x left l one) ls rs
    · obtain ⟨z,h,k⟩ := Free.commutes (side y right r two) rs ls
      exact ⟨z,k,h⟩

structure Certificate (source : Program) (p : Checked) (name : String) where
  scope : Hosted.Unwind source p name
  runnable : Runnable.Certificate source p scope.proc scope.frame.names
  closed : p.procs.all (·.decl.nativeLeaf.isNone)
  compatible : profile p

def certify (source : Program) (p : Checked) (name : String) : Result (Certificate source p name) := do
  if profile : profile p then
    if closed : p.procs.all (·.decl.nativeLeaf.isNone) then
      let frame ← (FrameOccupancy.Composition.certifySupplied source p name).mapError reprStr
      let scope ← (Hosted.unwind frame).mapError reprStr
      let authority ← (Authority.certify p).mapError reprStr
      let run ← (Runnable.certify source p name scope.proc scope.frame.names scope.resolved authority).mapError reprStr
      return ⟨scope,run,closed,profile⟩
    throw "the graph has native providers"
  throw "a dispatch requires a commutation proof for both arms"

theorem Certificate.connect (cert : Certificate src p name) (typed : Inputs p.records cert.scope.proc.decl args) :
    Connection (Source.entry p cfg policy cert.scope.proc args m) := by
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := Hosted.closed) (names := cert.scope.frame.names) cert.closed
  refine ⟨Runnable.unwind cert.scope cert.runnable typed answers accepts,?_⟩
  rintro _ _ ⟨ticks,ran⟩
  have hosted := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) ran
  rcases (cert.scope.prefixes typed answers hosted).outcome with ⟨live,_⟩ | ⟨_,_,_,_,end_⟩
  · have visits := live.visits cert.scope.control
    exact ⟨safe (Routing.activeTree visits),profile.independent cert.compatible visits⟩
  · cases end_; exact ⟨True.intro,True.intro⟩

theorem Certificate.complete (cert : Certificate src p name) (typed : Inputs p.records cert.scope.proc.decl args)
    (first : (Source.entry p cfg policy cert.scope.proc args m).run xs = .ok (.returned result_ hs bs,w)) :
    let e := Source.entry p cfg policy cert.scope.proc args m
    ∀ ys, e.run ys = .ok (.returned result_ hs bs,w) ↔ e.time xs ≤ ys.length := by
  have conn := cert.connect (cfg := cfg) (policy := policy) (m := m) typed
  exact fun ys => ⟨fun ran => (conn.result first ran).1 rfl,conn.run first⟩

end ViveProofs.Concurrency.Interference.Full
