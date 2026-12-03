-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Visible

/-! The construction library's contract parameterized by the
    selected publisher and disposer. The publisher may return a
    changed draft on refusal. The disposer receives precisely that
    draft and consumes it on both outcomes. -/
namespace Vive.Core.Reference.Library.Construction

open Dialogue

structure Bindings where
  publisher : Target
  disposer : Target
  deriving DecidableEq, Repr

def publish : Replies := ⟨#[.vacant,.value],#[.value,.vacant]⟩
def discard : Replies := ⟨#[.vacant],#[.vacant]⟩

def Bindings.ports (b : Bindings) : Ports := fun target =>
  if target = b.publisher then some publish else if target = b.disposer then some discard else none

def inputs : Cells := #[itemAt 0 0,.vacant]

def Bindings.script (b : Bindings) : Script :=
  let sent := Script.done true #[.vacant,itemAt 0 1]
  let refused := Script.done false #[.vacant,.vacant]
  let clean := Script.call b.disposer #[itemAt 0 0] discard refused refused
  .call b.publisher inputs publish sent clean

def checked (p : Checked) (q : CheckedProc) (b : Bindings) : Bool :=
  decide (dialogue? b.ports p q inputs = some b.script)

theorem implements {b : Bindings} (ok : checked p q b) : Implements p q inputs b.script :=
  dialogue_sound (of_decide_eq_true ok)

private def binding? (p : Checked) : Instr → Option Target
  | .step (.call name ..) .. => (p.findProc? name).map (Dialogue.target name)
  | _ => none

/-- Recover the concrete methods from the monomorphized library body,
    and verify the entire dialogue with those targets. -/
def bindings? (p : Checked) (q : CheckedProc) : Option {b : Bindings // checked p q b} := do
  let [publisher,disposer] := q.code.toList.filterMap (binding? p) | none
  let b := {publisher,disposer}
  if h : checked p q b then some ⟨b,h⟩ else none

/-- The calls visible at the selected bindings, with their complete reply
    frames. Refusal may change the pending object before disposal. -/
inductive Lifecycle (b : Bindings) (input : Value) : List Exchange → Machine.Stop → Prop
  | published {out : Slots} (consumed : out[0]! = none) (receipt : out[1]! = some result) :
      Lifecycle b input [⟨b.publisher,#[some input,none],true,out⟩] (.returned true #[none,some result])
  | disposed {out discarded : Slots} (revision : out[0]! = some draft) (vacant : out[1]! = none)
      (released : discarded[0]! = none) :
      Lifecycle b input
        [⟨b.publisher,#[some input,none],false,out⟩,⟨b.disposer,#[some draft],tag,discarded⟩]
        (.returned false #[none,none])

abbrev source (value : Value) (m : Memory) (policy : RunPolicy) := Env.initial #[some value] m policy

private theorem completes {b : Bindings}
    (t : Trace p oracle b.script (source input m policy) host xs stop mem last) : Lifecycle b input xs stop := by
  let e := source input m policy
  obtain ⟨published,out,mid,_,_,rfl,valid,more⟩ := t.exchange
  cases published
  · obtain ⟨draft,live⟩ := valid 0 (by decide)
    have vacant : out[1]! = none := valid 1 (by decide)
    obtain ⟨tag,discarded,_,_,_,rfl,shape,end_⟩ := more.exchange
    have released : discarded[0]! = none := by cases tag <;> exact shape 0 (by decide)
    simp only [ite_self] at end_
    obtain ⟨rfl,rfl⟩ := end_.finished
    have same : (e.bind out mid).slots #[itemAt 0 0] = #[some draft] := by
      change #[(world (e.bind out mid)).value (itemAt 0 0)] = _
      rw [answer_item live]
    rw [same]
    exact .disposed live vacant released
  · have consumed : out[0]! = none := valid 0 (by decide)
    obtain ⟨result,live⟩ := valid 1 (by decide)
    obtain ⟨rfl,rfl⟩ := more.finished
    have same : (e.bind out mid).slots #[.vacant,itemAt 0 1] = #[none,some result] := by
      change #[none,(world (e.bind out mid)).value (itemAt 0 1)] = _
      rw [answer_item live]
    rw [same]
    exact .published consumed live

/-- Every complete run invokes the publisher and returns its receipt,
    or invokes the disposer once on precisely the refused draft. -/
theorem publish_or_discard {b : Bindings} (cert : checked p q b)
    (replies : Supplied p oracle b.script (source value m policy) host)
    (run : Provider.Execution p policy oracle (Machine.frame q #[some value,none]) [] m host stop mem last) :
    ∃ xs, Trace p oracle b.script (source value m policy) host xs (visible q.decl.args.length stop) mem last ∧
      Lifecycle b value xs (visible q.decl.args.length stop) := by
  obtain ⟨xs,t⟩ := ((implements cert) replies).mp ⟨stop,run,rfl⟩
  exact ⟨xs,t,completes t⟩

end Vive.Core.Reference.Library.Construction
