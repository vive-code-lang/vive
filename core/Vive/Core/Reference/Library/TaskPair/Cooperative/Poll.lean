-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Loop

/-! Discover the selected polling method and its two
    literal results. An iteration either returns the
    value, retries a clear load or returns the error. -/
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

def status (w : UInt64) := w != 0
def yes (v : UInt64) := Route.done true #[itemAt 0 0,.word (.lit v),.vacant,wordAt 0 3]
def no (v : UInt64) := Route.done false #[itemAt 1 0,.vacant,.word (.lit v),wordAt 1 3]
def check (dst : Target) (v : UInt64) := Route.call dst #[itemAt 0 0] TaskGroup.Lane.check (.done false next) (no v)
def code_ (dst : Target) (hit miss : UInt64) := Route.branch (zero 3) (check dst miss) (yes hit)

structure Poll (p : Checked) (q : CheckedProc) where
  dst : Target
  hit : UInt64
  miss : UInt64
  handler : Atomic p dst .check
  chosen : Selection p handler.name
  plan : Summary observe p q (state 0) (ending p q)
  same : plan.route = code_ dst hit miss

def poll? (p : Checked) (q : CheckedProc) : Option (Poll p q) := do
  let plan ← summarize? quiet (fun _ => some TaskGroup.Lane.check) p q (state 0) (fun _ => point)
  let .branch _ (.call dst _ _ _ (.done false stop_)) (.done true go) := plan.route | none
  let some (.word (.lit hit)) := (go[1]? : Option Cell) | none
  let some (.word (.lit miss)) := (stop_[2]? : Option Cell) | none
  let h ← atomic? p dst .check
  if ok : plan.route = code_ dst hit miss then return ⟨dst,hit,miss,h,←select? p h.name,plan,ok⟩
  none

def waiting (id_ w : UInt64) : Slots := #[packed id_,word w]
def final_ (id_ w hit miss : UInt64) : Slots :=
  if status w then #[packed id_,word hit,none,word w] else #[packed id_,none,word miss,word w]

inductive Round (key input hit miss : UInt64) : List Mark → Bool → Slots → Prop
  | ready (nonzero : status input) : Round key input hit miss [] true (final_ key input hit miss)
  | error (zero : input = 0) (set_ : bits ≠ 0) :
    Round key input hit miss [.atomic (.load key bits)] false (final_ key input hit miss)
  | loop (zero : input = 0) : Round key input hit miss [.atomic (.load key 0)] false (waiting key input)

def start (id_ w : UInt64) (policy : RunPolicy) := Env.initial (pollArgs id_ w) {} policy

theorem Poll.round (s : Poll p q) (abi : Publication p d) :
    Needs (calls observe d p policy) (code_ s.dst s.hit s.miss) (start id_ w policy) (Round id_ w s.hit s.miss) := by
  simp only [code_,Needs]
  change if w == 0 then _ else _
  by_cases nonzero : w ≠ 0
  · have status_ : status w := by simp [status,nonzero]
    rw [if_neg (mt beq_iff_eq.mp nonzero)]
    have r := Round.ready (key := id_) (hit := s.hit) (miss := s.miss) status_
    rw [final_,if_pos status_] at r
    exact r
  have eq := Classical.not_not.mp nonzero
  subst w
  rw [if_pos (beq_self_eq_true _)]
  intro xs ok slots got
  rw [call s.handler.toMethod s.handler.ordinary] at got
  obtain ⟨bits,rfl,seen,rfl⟩ := TaskGroup.Scheduled.checked abi s.handler s.chosen got
  refine ⟨TaskGroup.Lane.checkProfile (id := ⟨0,id_⟩) seen,?_⟩
  by_cases value_ : bits = 0
  · subst bits
    exact Round.loop rfl
  · rw [if_neg (mt beq_iff_eq.mp value_)]
    exact Round.error rfl value_

end Vive.Core.Reference.Library.TaskPair.Cooperative
