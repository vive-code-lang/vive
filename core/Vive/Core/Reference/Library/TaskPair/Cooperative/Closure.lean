-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Polling

/-! Follow the closure adapter from its captured record
    to the polling body and back through release of the
    retained word. The release preserves shared memory. -/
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
open Dialogue.Scheduled (At Ending Local Exception)
open Interleaving.CallTree (Eval)
variable {cells : Cells}

private def discard {n : Adapter.Number Dialogue.Scalar} (here : q.code[pc]? = some (.step (.drop i) y z))
    (word_ : cells.number? (.reg i) = some n) (after : At observe p q y (cells.set! i .vacant) return_) :
    At observe p q pc cells return_ where
  route := after.route
  covers := by
    intro _ d e post log tag out except given run_
    obtain ⟨m,eff,xs,raw,rfl,rest⟩ := run_.effect here rfl
    obtain ⟨rfl,skip⟩ := TaskGroup.Scheduled.dropWord ((Dialogue.world e).arg word_) raw
    change observe.operation (.drop i) (Dialogue.site q pc cells e).slots m ⟨true,((Dialogue.world e).slots cells).set! i none,m⟩ = [] at skip
    rw [skip,List.nil_append]
    apply after.covers given
    change Eval _ _ _ _ ⟨q,y,(Dialogue.world e).slots (cells.set! i .vacant)⟩ _ _ _
    rw [Adapter.Env.put]
    exact rest

private def release (next_ : Local observe p q return_) : Local observe p q return_ := fun pc s =>
  match loc : q.code[pc]? with
  | some (.step (.drop i) y _) => do
    let ⟨_,has⟩ ← Adapter.Reader.number s (.reg i)
    return discard loc has (←next_ y (s.set! i .vacant))
  | _ => terminal pc s

def closure : Cells := #[item 0,itemAt 0 1,.vacant,.vacant]
def bound : Cells := #[itemAt 0 1,.vacant,.vacant,wordAt 0 0]
def profile : Replies := ⟨#[.keep 0,.word,.vacant,.keep 3],#[.keep 0,.vacant,.word,.keep 3]⟩
def result_ (ok : Bool) : Cells :=
  if ok then #[.vacant,itemAt 1 1,wordAt 0 1,.vacant] else #[.vacant,itemAt 1 1,.vacant,wordAt 0 2]
def invoke (dst : Target) := Route.call dst bound profile (.done true (result_ true)) (.done false (result_ false))

structure Closure (p : Checked) (q : CheckedProc) where
  target : Target
  child : Method p target
  ordinary : child.proc.decl.nativeLeaf = none
  poll : Poll p child.proc
  plan : Summary observe p q closure return_
  same : plan.route = invoke target

def closure? (p : Checked) (q : CheckedProc) : Option (Closure p q) := do
  let plan ← summarize? quiet (fun _ => some profile) p q closure release
  let .call dst .. := plan.route | none
  let child ← Dialogue.method? p dst
  let poll ← poll? p child.proc
  if valid : child.proc.decl.nativeLeaf.isNone ∧ plan.route = invoke dst then
    return ⟨dst,child,by simpa using valid.1,poll,plan,valid.2⟩
  none

end Vive.Core.Reference.Library.TaskPair.Cooperative
