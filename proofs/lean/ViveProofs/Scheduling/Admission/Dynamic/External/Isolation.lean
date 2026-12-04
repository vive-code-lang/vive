-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.WordPeers
import ViveProofs.Scheduling.Admission.Dynamic.Consistent

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (Independent)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
variable {poll : Poller σ}

abbrev Consistent (e : Session σ) (poll : Poller σ) := e.Consistent Projection.hosted (act e poll)

namespace Workers
variable (c : Workers src p name target nominal)

/-- Structural layout of concurrent writes and callers of
    the grant stream. Provider effects are treated separately. -/
structure Isolation where
  one : single p
  plan : Interference.Plan p c.names (parallelBytes p)

def protection := Interference.plan? c.scope (parallelBytes p)

def isolation : Result c.Isolation := do
  if one : single p then return ⟨one,← c.protection⟩
  throw "both children can consume launch decisions"

def Protected (xs : Actuals) := ∃ plan : Interference.Plan p c.names (parallelBytes p), plan.input c.scope.proc (c.args xs) {}

def allProtected := c.protection.toOption.any (·.unrestricted c.scope.proc)

theorem protected_inputs (h : c.allProtected) : c.Protected xs := by
  cases case_ : c.protection <;> simp only [allProtected,case_,Except.toOption,Option.any] at h
  · contradiction
  exact ⟨_,Interference.Plan.any_memory h⟩

def Admissible (xs : Actuals) := ∃ i : c.Isolation, i.plan.input c.scope.proc (c.args xs) {}

theorem protected_ (h : c.Admissible xs) : c.Protected xs := ⟨h.choose.plan,h.choose_spec⟩

def universal := c.isolation.toOption.any (·.plan.unrestricted c.scope.proc)

theorem inputs (h : c.universal) : c.Admissible xs := by
  cases case_ : c.isolation <;> simp only [universal,case_,Except.toOption,Option.any] at h
  · contradiction
  exact ⟨_,Interference.Plan.any_memory h⟩

def Separated (xs : Actuals) := outside p = true ∧ c.Admissible xs
def unrestricted := outside p && c.universal

theorem any_input (h : c.unrestricted) : c.Separated xs :=
  (Bool.and_eq_true_iff.mp h).imp_right (c.inputs ·)

theorem solo (law : c.Separated xs) : outside p := law.1

def Coherent (xs : Actuals) (poll : Poller σ) := Arranged p poll ∧ c.Admissible xs

def Shareable (xs : Actuals) (poll : Poller σ) := Arranged p poll ∧ c.Protected xs

theorem shareable (law : c.Coherent xs poll) : c.Shareable xs poll := ⟨law.1,c.protected_ law.2⟩

theorem outer (law : c.Separated xs) : c.Coherent xs poll := ⟨.inl law.1,law.2⟩

theorem errors (law : c.Coherent xs poll) : c.Separated xs ∨ NoErrors poll :=
  law.1.errors.imp_left (fun ok => ⟨ok,law.2⟩)

theorem single_service (input : c.Admissible xs) (one : WordService.alone p) (g : WordService.Generator σ) :
    c.Coherent xs (WordService.build frames g) := ⟨WordService.lone one g,input⟩

variable (fit : aligned c.proc xs) (service : Supplies p c.names d poll) (law : c.Coherent xs poll)
include c fit service law

omit law in
theorem memory_plan (effects : outside p ∨ Portable poll) (protected_ : c.Protected xs) (seen_ : (c.session d cfg policy xs m host).Seen t s) :
    Independent (Interference.advance p cfg policy) s.1.memory (job t) := by
  have known := c.visits fit service.replies seen_
  have act := (Interference.known known).2
  obtain ⟨plan,input⟩ := protected_
  cases plan with
  | shared all =>
    apply Interference.pairs
    exact fun l r _ => Interference.Commute.reads
      ((act _ (Interference.present l)).accepts all) ((act _ (Interference.present r)).accepts all)
  | independent _ jobs =>
    exact Interference.gates.independent jobs known (fun h => by cases h)
  | partitioned all jobs grants plan =>
    have tree := c.assigned fit service effects all grants plan input seen_
    exact Interference.gates.independent jobs known fun _ => tree.compatible fun a v => Hosted.has_rights grants (act a v).1

omit law in
theorem protected_memory (profile : Arranged p poll) (protected_ : c.Protected xs) (seen_ : (c.session d cfg policy xs m host).Seen t s) :
    Independent (Interference.advance p cfg policy) s.1.memory (job t) :=
  c.memory_plan fit service profile.effects protected_ seen_

theorem orders : (c.session d cfg policy xs m h).AllOrders := by
  rcases law.1.errors with h | strong
  · exact c.all fit service h
  intro t s bits i _ _ past _ j
  exact (past.ready (c.available fit service.replies (strong.accepts service.linked))).now j bits

theorem coordinated : Consistent (c.session d cfg policy xs m h) poll where
  toTracks := c.coupled fit service
  clean := by rintro _ ⟨_,_,_,seen_,rfl⟩; exact (c.safe fit service.replies seen_).1
  independent := by
    rintro _ ⟨_,_,_,seen_,rfl⟩
    have known := c.visits fit service.replies seen_
    have basic := c.protected_memory fit service law.1 (c.protected_ law.2) seen_
    exact law.1.stable_ known (Dynamic.independent law.2.choose.one known basic)

omit law in
theorem consistent (apart : c.Separated xs) : Consistent (c.session d cfg policy xs m h) poll :=
  c.coordinated fit service (c.outer apart)

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
