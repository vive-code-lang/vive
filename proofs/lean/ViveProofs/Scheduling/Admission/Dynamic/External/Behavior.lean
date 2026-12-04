-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.ErrorTime
import ViveProofs.Scheduling.Admission.Dynamic.External.Infinite
import ViveProofs.Scheduling.Admission.Dynamic.External.SourceRun

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (Converges)

inductive Behavior (σ : Type)
  | returned (value : Option Packet) (state : Store σ)
  | failed (message : String)
  | ongoing

def describes (p : Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ) (name : String)
    (xs : Actuals) (x : Store σ) : Behavior σ → Prop
  | .returned v z => (source p pol (settled poll)).produces name xs x v z
  | .failed why => Diagnostic p pol poll name xs x why
  | .ongoing => Infinite p pol poll name xs x

def exhibits (e : Session σ) (xs : Actuals) (b : Bits) (width : Nat) : Behavior σ → Prop
  | .returned v z => ∃ n slots, Exact e b n (.returned v.isSome slots) z ∧ emitted xs.length width v slots ∧ returned xs slots
  | .failed why => ∃ n, ErrorAt e b n why
  | .ongoing => ∀ order, e.Forever b order

private theorem equal_value {step : Lexical.SmallStep.Dispatch ι ω} (det : Lexical.SmallStep.Functional step)
    (h : Lexical.SmallStep.Path step c x d y) (val : d = .done v) (also : Lexical.SmallStep.Finite step c x w z) :
    v = w ∧ y = z := by
  induction h with
  | refl =>
    cases val
    cases also with
    | refl => exact ⟨rfl,rfl⟩
    | cons one _ => cases one
  | cons one _ ih =>
    cases also with
    | refl => cases one
    | cons other rest =>
      obtain ⟨rfl,rfl⟩ := Lexical.SmallStep.Tick.unique det one other
      exact ih val rest

theorem unique_result {poll : Poller σ} {x a b : Store σ}
    (left : (source src pol (settled poll)).produces name xs x v a)
    (right : (source src pol (settled poll)).produces name xs x w b) : v = w ∧ a = b :=
  equal_value (Lexical.SmallStep.fixed (exclusive poll)) (Lexical.SmallStep.returns_iff.mpr left) rfl (Lexical.SmallStep.returns_iff.mpr right)

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Coherent xs poll) (fit : aligned c.proc xs)

include c ok service law fit

theorem describes_iff {x : Store σ} : describes src pol poll name xs x ans ↔
    exhibits (c.session d cfg pol xs x.1 x.2.2) xs x.2.1 (resultWidth c.proc) ans := by
  cases ans with
  | returned v z => exact (c.exact_iff ok service (c.compatible law)).trans (and_iff_right fit)
  | failed why => exact c.exact_error ok service law fit
  | ongoing => exact ⟨fun h _ => c.ongoing ok service law fit h,fun all => (c.forever_iff ok service law fit).mpr (all id)⟩

theorem unique_behavior {x : Store σ} : ∃ answer, ∀ actual, describes src pol poll name xs x actual ↔ actual = answer := by
  let p_ := source src pol (settled poll)
  by_cases converges : Converges p_ name xs x
  · obtain ⟨v,z,done⟩ := converges
    refine ⟨.returned v z,fun actual => ⟨?_,fun eq => eq.symm ▸ done⟩⟩
    cases actual with
    | returned w t =>
      intro other
      obtain ⟨rfl,rfl⟩ := unique_result done other
      rfl
    | failed msg => exact fun h => (alternative.mpr (.inr (Diagnostic.blocks h)) ⟨v,z,done⟩).elim
    | ongoing => exact fun h => (Infinite.unfinished h ⟨v,z,done⟩).elim
  by_cases bad : ∃ msg, Diagnostic src pol poll name xs x msg
  · obtain ⟨msg,err⟩ := bad
    refine ⟨.failed msg,fun actual => ⟨?_,fun eq => eq.symm ▸ err⟩⟩
    cases actual with
    | returned w t => exact fun h => (converges ⟨w,t,h⟩).elim
    | failed label =>
      intro another
      obtain ⟨n,time⟩ := (c.exact_error (cfg := {}) ok service law fit).mp err
      obtain ⟨ticks,i,failed_⟩ := (c.error_iff (cfg := {}) ok service law fit).mp another
      exact congrArg Behavior.failed ((time _ _ _).mp failed_).2
    | ongoing => exact fun h => (Infinite.diagnostic h err).elim
  have endless_ := (infinite_cases c.toSequential ok fit service.words).mpr ⟨converges,bad⟩
  refine ⟨.ongoing,fun actual => ⟨?_,fun eq => eq.symm ▸ endless_⟩⟩
  cases actual with
  | returned w t => exact fun h => (converges ⟨w,t,h⟩).elim
  | failed why => exact fun h => (bad ⟨why,h⟩).elim
  | ongoing => exact fun _ => rfl

end Workers

def Meaning (src : Result Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ) (name : String)
    (xs : Actuals) (x : Store σ) (out : Behavior σ) := ∃ p, src = .ok p ∧ describes p pol poll name xs x out

def Execution (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (x : Store σ) (out : Behavior σ) :=
  AtRoot compiled target fun p q => exhibits (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) x.1 d x.2.2)
    xs x.2.1 (resultWidth q) out

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (separated : c.workers.Coherent xs poll) (fit : aligned c.workers.proc xs)
include c ok separated fit

/-- For a fixed launch stream, the original source specifies a
    unique behavior. Every physical worker order has this
    behavior, including its precise threshold on finite paths. -/
theorem behavior (service : Supplies c.graph c.workers.names d poll) (x : Store σ) :
    ∃ answer, ∀ out, (Meaning (src.map meaning) pol poll name xs x out ↔ out = answer) ∧
      (Execution compiled target d cfg pol xs x out ↔ out = answer) := by
  obtain ⟨v,only_⟩ := c.workers.unique_behavior (x := x) (pol := pol) ok service separated fit
  refine ⟨v,fun out => ⟨?_,?_⟩⟩
  · simpa only [Meaning,c.origin,Except.ok.injEq,exists_eq_left'] using only_ out
  · rw [Execution,c.at_root]
    exact (c.workers.describes_iff ok service separated fit).symm.trans (only_ out)

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
