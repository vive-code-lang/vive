-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Spec
import ViveProofs.Expressions.Resources

/-! A captured resource invocation publishes its selected exit
    and all public result slots. Its finite outcomes include
    the entire native receipt history and final world, including
    the ordered cleanup of suspended callers after a fault. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Owned
open Resources (Text Protocol Certificate)
abbrev ResultValue := Bool × Slots

def ports (t : Text) (name : String) (args : Slots) (_ : CheckedProc) : Interface ResultValue where
  args := args
  publishes v ok out := v.1 = ok ∧ ∃ p, t.program = .ok p ∧ p.publicSlots name out = v.2

inductive Cleanup where
  | immediate
  | ordered

def Cleanup.verified (c : Certificate t built name target) : Cleanup → Bool
  | .immediate => c.inert
  | .ordered => c.ordered

def point (t : Text) (name : String) (policy : RunPolicy) (o : Provider.Oracle σ)
    (xs : Slots) (w : World σ) (e : End ResultValue) (z : World σ) (cleanup := Cleanup.immediate) : Prop :=
  match e with
  | .result r => t.produces policy o name xs w.1 w.2 r.1 r.2 z.1 z.2
  | .fault msg => match cleanup with
    | .ordered => t.fault policy o name xs w.1 w.2 msg z.1 z.2
    | .immediate => t.issue policy o name xs w.1 w.2 (.fault msg) z.1 z.2
  | .blocked => t.issue policy o name xs w.1 w.2 .blocked z.1 z.2
  | .request key args => Resources.Requests.Captured t name policy o (Protocol.atRequest key args z) xs w.1 w.2

def source (t : Text) (name : String) (policy : RunPolicy) (o : Provider.Oracle σ) (xs : Slots)
    (w : World σ) (cleanup := Cleanup.immediate) : Observation ResultValue σ → Prop
  | .at_ log e z => point t name policy (logging o) xs (recorded w []) e (recorded z log) cleanup
  | .forever history => Resources.Interactions.Captured t name policy o xs w.1 w.2 history

variable {o : Provider.Oracle σ} {w z : World σ} {c : Certificate t built name target}

private theorem published (c : Certificate t built name target) :
    Resources.CompiledEmits t.program built name target policy o args w.1 w.2 v.1 v.2 z.1 z.2 ↔
      finite c.graph policy o c.verified.worker (ports t name args c.verified.worker) w (.result v) z := by
  obtain ⟨bit,value⟩ := v
  have parsed := Resources.Text.authored c.read
  cases bit <;> simp [-Checked.findProc?_eq,finite,ports,Resources.CompiledEmits,Lexical.Owned.Exact.Emits,parsed,c.built,c.selected,c.verified.selected,and_comm]

theorem ends (proof : Protocol c) {cleanup : Cleanup} (order : cleanup.verified c) (valid : t.accepts name xs o) :
    point t name policy o xs w e z cleanup ↔ finite c.graph policy o c.verified.worker (ports t name xs c.verified.worker) w e z := by
  cases e with
  | result v => exact (c.emits_iff ((c.accepts_iff proof.roles).mp valid)).trans (published c)
  | request k args =>
    simp only [point]
    rw [Resources.Requests.issued_iff proof valid]
    simp [-Checked.findProc?_eq,Resources.Requests.Compiled,c.built,c.selected,c.verified.selected,finite,ports]
  | blocked => exact (c.blocks_iff proof.reports ((c.accepts_iff proof.roles).mp valid)).trans c.compiled_incident
  | fault _ =>
    cases cleanup with
    | immediate => exact (proof.incident_iff order valid).trans c.compiled_incident
    | ordered => exact (proof.ordered_iff order valid).trans c.compiled_incident

theorem compiled_iff (proof : Protocol c) {cleanup : Cleanup} (order : cleanup.verified c) (valid : t.accepts name xs o) :
    source t name policy o xs w cleanup obs ↔ compiled built target (ports t name xs) policy o w obs := by
  rw [Behavior.selected c.built c.selected c.verified.selected]
  cases obs with
  | at_ => exact ends proof order (Resources.Requests.retained valid contents)
  | forever tape =>
    change Resources.Interactions.Captured _ _ _ _ _ _ _ _ ↔ _
    rw [Resources.Interactions.history_iff proof valid]
    simp [-Checked.findProc?_eq,Resources.Interactions.Compiled,c.built,c.selected,c.verified.selected,reference,ports]

end Owned

end ViveProofs.Expressions.Behavior

