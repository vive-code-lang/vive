-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Perform

/-! Recognize a polling loop by its restored entry frame
    after a successful check. A backedge carries the
    token and captured word for its next iteration. -/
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

def pollArgs (id_ w : UInt64) : Slots := #[packed id_,none,none,word w]
def state (n : Nat) : Cells := #[itemAt n 0,.vacant,.vacant,wordAt n 3]
def next : Cells := #[itemAt 1 0,wordAt 1 3]

def ending (p : Checked) (q : CheckedProc) : Ending Mark :=
  fun d policy b frame log tag slots =>
    if frame.size = 2 then visit d p policy q #[frame[0]!,none,none,frame[1]!] log tag slots
    else return_ d policy b frame log tag slots

private def done (here : q.code[pc]? = some (.ret b)) (width : 4 ≤ cells.size) :
    At observe p q pc cells (ending p q) where
  route := .done b (cells.toList.take 4).toArray
  covers := by
    intro _ d e _ _ _ _ _ expected path
    obtain ⟨rfl,rfl,rfl⟩ := path.finished here
    apply Exception.normal
    refine ⟨[],[],_,_,rfl,expected,?_⟩
    have size : (e.slots (cells.toList.take 4).toArray).size = 4 := by
      simp [Env.slots,Adapter.Env.slots,Nat.min_eq_left width]
    simp only [ending,size]
    refine ⟨rfl,rfl,?_⟩
    simp [Prefix,Dialogue.site,Adapter.site,Env.slots,Adapter.Env.slots]

private def loop (clear : VacantLocals q n) (same : cells = (state 1).enter n) (at_ : pc = 0) :
    At observe p q pc cells (ending p q) where
  route := .done false next
  covers := by
    intro _ d e _ log tag slots _ expected path
    apply Exception.normal
    refine ⟨[],log,false,e.slots next,rfl,expected,?_⟩
    change visit d p e.policy q (e.slots (state 1)) log tag slots
    rw [at_,same] at path
    change Eval _ _ _ _ ⟨_,_,(Dialogue.world e).slots ((state 1).enter n)⟩ _ _ _ at path
    rw [(Dialogue.world e).enter _ clear] at path
    exact path

def point : Local observe p q (ending p q) := fun pc s =>
  match here : q.code[pc]? with
  | some (.ret _) => if width : 4 ≤ s.size then some (done here width) else none
  | _ =>
    let n := q.decl.locals.length
    if eq : pc = 0 ∧ s = (state 1).enter n ∧ VacantLocals q n then some (loop eq.2.2 eq.2.1 eq.1) else none

end Vive.Core.Reference.Library.TaskPair.Cooperative
