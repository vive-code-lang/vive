-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Primitive
import Vive.Core.Reference.Typing.Ownership.Calls
import Vive.Core.Reference.Typing.Preservation
import Vive.Core.Reference.Provider.Terminal
import Vive.Core.Reference.FrameOccupancy.Lifetime

/-! The active frame and every suspended caller account for the
    resources held by the invocation. Consuming the callee's return restores the
    caller's custody, and fault unwind releases the whole stack. -/
namespace Vive.Core.Reference.Typed.Accounting
open Ownership
open Typing (Notes WellTyped Reached)
open Machine (Frame Continuation Next)
open FrameOccupancy.Composition (Inputs)

/-- A native leaf is responsible for its exit, public slots and
    the assets it receives. This applies only to a typed invocation. -/
structure Receipt (rs : List Record) (d : Proc) (args : Slots) (m : Memory) (out : Effect) : Prop where
  promise : PromisedExit d args out.ok out.slots
  parameters : Parameters rs d (d.liveOnExit out.ok) out.slots
  free : PublicOnly d out.slots
  logs : Appends m out.mem
  cost : Asset.capacity.frame args ≤ m.held → Ownership.Step args m out

def Pays (p : Checked) (oracle : Provider.Oracle σ) :=
  ∀ name target leaf, Machine.findProc p name = .ok target → target.decl.nativeLeaf = some leaf →
    ∀ args m host out next, oracle leaf args m host out next → Inputs p.records target.decl args →
      Receipt p.records target.decl args m out

theorem Pays.closed : Pays p (@Provider.closed σ) := by
  unfold Pays
  intros; contradiction

theorem Pays.ofAccounted (law : Ownership.Accounted p oracle) (logs : Durable oracle)
    (statuses : Provider.Supplies p oracle PromisedExit) : Pays p oracle := by
  intro n q leaf hit native args m host out next ran inputs
  have outputs := law.1 n q leaf hit native args m host out next ran inputs
  exact ⟨statuses n q leaf hit native args m host out next ran,output_parameters outputs,
    fun a _ past => outputs.free a past,logs leaf args m host out next ran,law.2 n q leaf hit native args m host out next ran inputs⟩

theorem Pays.supplied (given : Pays p oracle) : Provider.Supplies p oracle (Reply p.records) := by
  intro n q leaf hit native args m host out next ran inputs
  obtain ⟨promise,ps,_⟩ := given n q leaf hit native args m host out next ran inputs
  exact ⟨promise,ps⟩

/-- All storage reachable in this execution is held in the ordinary frames. -/
def NoPools (p : Checked) (root : String) (n : Notes) :=
  ∀ {q pc op y z}, Reached p root n q pc → q.code[pc]? ≠ some (.step (.destination op) y z)

theorem NoPools.noFinish (h : NoPools p root n) : NoPoolFinish p root n := fun reach site => h reach site

private def Joined (rs : List Record) (d : Proc) (saved : Continuation) :=
  ∀ ok slots, Parameters rs d (d.liveOnExit ok) slots → PublicOnly d slots → ∀ a : Asset,
    a.frame (restoreArgs saved.caller.slots saved.args (restoreParents saved.parents slots)) =
      a.frame saved.caller.slots + a.frame slots

private inductive Saved (rs : List Record) (root : CheckedProc) : CheckedProc → List Continuation → Prop where
  | entry (mono : root.decl.params = []) : Saved rs root root []
  | call (mono : callee.decl.params = []) (resume : Joined rs callee.decl k)
      (tail : Saved rs root k.caller.proc ks) : Saved rs root callee (k :: ks)

private theorem Saved.mono (s : Saved rs root q ks) : q.decl.params = [] := by
  cases s <;> assumption

def Returns (rs : List Record) (q : CheckedProc) : Machine.Stop → Prop
  | .returned ok slots => Parameters rs q.decl (q.decl.liveOnExit ok) slots ∧ PublicOnly q.decl slots
  | .fault _ => True

private def Kept (rs : List Record) (q : CheckedProc) : Next → Prop
  | .next f stack _ => Saved rs q f.proc stack
  | .stop stop _ => Returns rs q stop

structure Program (p : Checked) (root : String) (n : Notes) : Prop where
  typed : WellTyped p root n
  dispatch : Dispatch p root n
  concrete : Instantiated p root n
  forms : RecordForms p.records
  tags : WordTags p.records
  ordinary : NoPools p root n

private theorem Program.step (law : Program p root n) (hosted : Pays p oracle)
    (active : Active p root n policy f.proc input f.pc f.slots) (saved : Saved p.records q f.proc stack)
    (funds : assets f stack .capacity ≤ m.held) (ran : Provider.Step p policy oracle f stack m state next final) :
    Appends m (memory next) ∧ Kept p.records q next ∧ Balance (assets f stack) m (remaining next) (memory next) := by
  have enough : Asset.capacity.frame f.slots ≤ m.held := Nat.le_of_add_right_le funds
  cases ran with
  | foreign call =>
    cases call with
    | dispatch site prepared found native actual =>
      have selected := Provider.resolved found
      have lookup := selected
      rw [← Checked.findProc?_eq] at lookup
      have custody := (active.custody law.typed law.concrete site lookup prepared).2
      have inputs := active.arguments law.typed law.concrete site prepared selected
      have receipt := hosted _ _ _ found native _ _ _ _ _ actual inputs
      have started := custody.entered .capacity
      have cost := receipt.cost (by omega)
      refine ⟨receipt.logs,saved,cost.1,fun a => ?_⟩
      have returned := custody.returned receipt.parameters receipt.free a
      have passed := custody.entered a
      have transferred := cost.2 a
      simp only [remaining,memory,Provider.resume,assets,returned]
      dsimp only at transferred
      omega
  | ordinary raw =>
    refine ⟨advance_receipts raw,?_⟩
    cases InstructionStep.observed raw with
    | fault site => exact ⟨True.intro,fault site funds raw⟩
    | jump | refused => exact ⟨saved,same (fun _ => rfl)⟩
    | op site ran =>
      have paid := active.cost law.typed law.forms law.tags site saved.mono (by
        rintro _ rfl
        exact law.ordinary active.position.reached site) enough ran
      exact ⟨saved,Balance.extend paid (fun a => weight (fun (k : Continuation) => a.frame k.caller.slots) stack)⟩
    | call site prepared found ordinary =>
      have lookup := found
      rw [← Checked.findProc?_eq] at lookup
      obtain ⟨mono,custody⟩ := active.custody law.typed law.concrete site lookup prepared
      refine ⟨.call mono (fun _ _ => custody.returned) saved,same (fun a => ?_)⟩
      have balance := custody.entered a
      simp only [remaining,assets,weight.cons,Machine.frame,Asset.entry]
      omega
    | ret site =>
      have params := active.outputs law.typed site
      have free := active.publicOnly law.typed saved.mono site
      cases stack with
      | nil =>
        cases saved
        exact ⟨⟨params,free⟩,same (fun _ => rfl)⟩
      | cons k tail =>
        cases saved with
        | call _ restore prior =>
          refine ⟨prior,same (fun a => ?_)⟩
          have sum := restore _ _ params free a
          simp only [remaining,assets,weight.cons,sum]
          omega

private theorem Program.saved (law : Program p root n) (hosted : Pays p oracle)
    (lookup : p.findProc? root = some q) (mono : q.decl.params = []) (inputs : Inputs p.records q.decl args)
    (funds : Asset.capacity.frame args ≤ m.held) (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    Saved p.records q f.proc stack ∧ Balance (fun a => a.frame args) m (assets f stack) mem ∧ Appends m mem := by
  induction run with
  | begin => exact ⟨.entry mono, same (fun a => (a.entry ..).symm),.same rfl rfl⟩
  | next prior step ih =>
    obtain ⟨s,bal,logs⟩ := ih
    obtain ⟨_,here⟩ := prefix_typed law.typed law.dispatch law.concrete law.forms law.tags (NoPools.noFinish law.ordinary)
      lookup inputs hosted.supplied prior
    obtain ⟨append_,saved,kept⟩ := law.step hosted here s (bal.funded funds) step
    exact ⟨saved,bal.trans kept,logs.trans append_⟩

/-- Balance includes the active procedure and every suspended frame.
    The statement also applies to a prefix of a divergent execution. -/
theorem Program.prefix_ (law : Program p root n) (hosted : Pays p oracle)
    (lookup : p.findProc? root = some q) (mono : q.decl.params = []) (inputs : Inputs p.records q.decl args)
    (funds : Asset.capacity.frame args ≤ m.held) (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    Balance (fun a => a.frame args) m (assets f stack) mem ∧ Appends m mem :=
  (law.saved hosted lookup mono inputs funds run).2

/-- The final operands live in the declared formals on either return.
    Unwinding a fault accounts for all outstanding frame assets. -/
theorem Program.execution (law : Program p root n) (hosted : Pays p oracle)
    (lookup : p.findProc? root = some q) (mono : q.decl.params = []) (inputs : Inputs p.records q.decl args)
    (funds : Asset.capacity.frame args ≤ m.held) (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host result mem state) :
    Returns p.records q result ∧ Balance (fun a => a.frame args) m (remaining (.stop result mem)) mem ∧ Appends m mem := by
  obtain ⟨_,_,_,_,prior,last⟩ := run.terminal .begin
  obtain ⟨_,active⟩ := prefix_typed law.typed law.dispatch law.concrete law.forms law.tags (NoPools.noFinish law.ordinary)
    lookup inputs hosted.supplied prior
  obtain ⟨saved,bal,logs⟩ := law.saved hosted lookup mono inputs funds prior
  obtain ⟨append_,exit_,paid⟩ := law.step hosted active saved (bal.funded funds) last
  exact ⟨exit_,bal.trans paid,logs.trans append_⟩

end Vive.Core.Reference.Typed.Accounting
