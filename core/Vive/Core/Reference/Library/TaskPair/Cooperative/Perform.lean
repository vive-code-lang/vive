-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Journal

/-! Check the job callback that branches on a word field.
    Both exits return the same record, routed to the
    error slot for zero and to the value slot otherwise. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)
open TaskGroup.Lane (arg)
open TaskGroup.Scheduled (signalled)
open Dialogue.Scheduled (call)
variable {q : CheckedProc} {d : Driver σ} {e : Env}
open Dialogue (Condition wordAt)
open Dialogue.Scheduled (summarize? terminal)
open TaskGroup.Lane (worked workArgs scalar)
variable {id_ w : UInt64}

def job (w : UInt64) := Value.record [.word w]
def item (i : Nat) : Cell := .object (.tuple [.word (.ref (.slot (0,i)))])
def params : Cells := #[item 0,.vacant,.vacant]
def zero (i : Nat) : Condition := ⟨.eq,.ref (.slot (0,i)),.lit 0⟩

def route : Route :=
  .branch (zero 0) (.done false #[.vacant,.vacant,item 0]) (.done true #[.vacant,item 0,.vacant])

structure Perform (p : Checked) (q : CheckedProc) where
  plan : Summary observe p q params return_
  same : plan.route = route

def perform? (p : Checked) (q : CheckedProc) : Option (Perform p q) := do
  let plan ← summarize? quiet (fun _ => none) p q params (fun _ => terminal)
  if eq : plan.route = route then return ⟨plan,eq⟩
  none

private def test (w : UInt64) (policy : RunPolicy) := Env.initial #[word w] {} policy

def response (w : UInt64) (xs : List Mark) (tag : Bool) (slots : Slots) :=
  xs = [] ∧ tag = (w != 0) ∧ slots = worked (w != 0) (job w)

private theorem rule (w : UInt64) : Needs (calls observe d p policy) route (test w policy) (response w) := by
  simp only [route,Needs]
  change if w == 0 then response w [] false _ else response w [] true _
  cases value_ : w == 0 <;> simp only [Bool.false_eq_true,↓reduceIte,response,bne,value_,Bool.not_false,Bool.not_true]
  all_goals exact ⟨trivial,trivial,rfl⟩

theorem Perform.exact (r : Perform p q) (actual : visit d p policy q (workArgs (job w)) log tag out) :
    log = [] ∧ tag = (w != 0) ∧ Prefix (worked (w != 0) (job w)) out := by
  have go := rule (p := p) (d := d) (policy := policy) w
  rw [←r.same] at go
  obtain ⟨_,_,_,_,rfl,⟨rfl,rfl,rfl⟩,rfl,eq,seen⟩ := r.plan.follows (e := test w policy) go actual
  exact ⟨rfl,eq,seen⟩

end Vive.Core.Reference.Library.TaskPair.Cooperative
