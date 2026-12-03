-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry
import ViveProofs.Concurrency.Decisions.Verify

/-! # Policy-dependent host observations under all worker schedules

    For a fixed list of host inputs, infer the decision tree of public
    reports. The certificate quantifies over every allocation policy
    and schedule, including traces whose internal winners differ.
    Every scheduled outcome agrees with the public call on named
    outputs, faults, allocation receipts and external byte regions. -/
namespace ViveProofs.HostEntry.Decisions
open Vive.Core Reference
open Concurrency.Decisions (Budget origin)
open Interleaving.Schedule (run)

abbrev Observation := RunReport × Array ByteArray

deriving instance DecidableEq for RunReport
local instance (a b : ByteArray) : Decidable (a = b) := by
  cases a; cases b
  simp only [ByteArray.mk.injEq]
  infer_instance

instance : DecidableEq Observation := inferInstance

structure Certificate (p : Checked) (name : String) (values : List HostInput) (b : Budget) where
  entry : Vive.Core.HostEntry
  prepared : prepareHostEntry p name = .ok entry
  args : Slots
  memory : Memory
  initial : entry.bind values = .ok (args,memory)
  answers : Concurrency.Decisions.Certificate entry.program {} entry.proc args memory b entry.report

def certify (p : Checked) (name : String) (xs : List HostInput) (b : Budget) : Result (Certificate p name xs b) :=
  match h : prepareHostEntry p name with
  | .error why => .error why
  | .ok e =>
    match init : e.bind xs with
    | .error why => .error why
    | .ok (args,m) => do
      let answers ← Concurrency.Decisions.certify e.program {} e.proc args m b e.report
      return ⟨e,h,args,m,init,answers⟩

namespace Certificate
variable {p : Checked} {xs : List HostInput} {name : String} {b : Budget} (c : Certificate p name xs b)

def outcome (policy : RunPolicy) : Observation := c.answers.val.read policy

def run (policy : RunPolicy) (ticks : List Nat) :=
  let (t,w) := origin c.entry.proc c.args c.memory
  Interleaving.Schedule.run c.entry.program {} policy t w ticks

theorem public (policy : RunPolicy) (enough : b.public c.entry.program ≤ fuel) : runHostObserved p name xs fuel policy = .ok (c.outcome policy) := by
  obtain ⟨s,z,ran,ok⟩ := (c.answers.property policy).callable (Prepared.checked c.prepared).capabilities enough
  simpa [runHostObserved,c.prepared,c.initial,Vive.Core.HostEntry.runObserved,Vive.Core.HostEntry.invokes c.prepared,ran,bind,Except.bind,outcome] using ok

theorem observed (h : runHostObserved p name xs k policy = .ok x) : x = c.outcome policy := by
  simp only [runHostObserved,c.prepared,c.initial,Vive.Core.HostEntry.runObserved,Vive.Core.HostEntry.invokes c.prepared,bind,Except.bind] at h
  obtain ⟨⟨s,z⟩,ran,out⟩ := Result.bind_ok h
  exact Except.ok.inj (out.symm.trans ((c.answers.property policy).observed ran))

theorem completes {ticks : List Nat} (enough : b.workers ≤ ticks.length) :
    ∃ s hs bs w, c.run policy ticks = .ok (.returned s hs bs,w) ∧ c.entry.report s w.memory = .ok (c.outcome policy) :=
  (c.answers.property policy).2.finish enough

theorem scheduled (h : c.run policy ticks = .ok (.returned s hs bs,w)) : c.entry.report s w.memory = .ok (c.outcome policy) :=
  (c.answers.property policy).2.terminal h

/-- At a root with no live formals the certified observation covers
    every valid host invocation. -/
theorem nullary (c : Certificate p name [] b) (valid : ValidInputs c.entry.program.records c.entry.proc.decl.args values)
    (enough : b.public c.entry.program ≤ fuel) : runHostObserved p name values fuel policy = .ok (c.outcome policy) := by
  have init := (bound c.prepared).mp c.initial
  obtain ⟨_,given,_⟩ := init
  have empty : values = [] := List.eq_nil_of_length_eq_zero (valid.1.symm.trans given.arity.symm)
  rw [empty]
  exact c.public policy enough

end Certificate
end ViveProofs.HostEntry.Decisions
