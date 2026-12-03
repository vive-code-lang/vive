-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Closure

/-! The call through the closure returns the polling body's
    literal selected by its captured input and the original
    token. Its journal is the polling body's load sequence. -/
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

def selected (hit miss : UInt64) (ok : Bool) := Value.word (if ok then hit else miss)

private def entered (id_ w : UInt64) (policy : RunPolicy) := Env.initial #[word w,packed id_] {} policy

private def inputs_ (id_ w hit miss : UInt64) (ok : Bool) :=
  if ok then #[packed id_,word hit,none,word w] else #[packed id_,none,word miss,word w]

private theorem typed (h : Prefix (inputs_ id_ w hit miss ok) slots) :
    (profile.on ok).holds (pollArgs id_ w) slots := by
  cases ok
  all_goals
    intro i hi
    change i < 4 at hi
    rw [h.read i hi]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

private theorem output_ (h : Prefix (inputs_ id_ w hit miss ok) slots) :
    ((entered id_ w policy).bind slots {}).slots (result_ ok) = reply id_ ok (selected hit miss ok) := by
  have slot (i : Nat) : scalar ((entered id_ w policy).bind slots {}) 0 i =
      (match slots[i]!.getD (.word 0) with | .word v => v | _ => 0) := rfl
  cases ok
  · change #[none,packed id_,none,word (scalar _ 0 2)] = _
    rw [slot,h.read 2 (by change 2<4; decide)]; rfl
  · change #[none,packed id_,word (scalar _ 0 1),none] = _
    rw [slot,h.read 1 (by change 1<4; decide)]; rfl

variable (r : Closure p q) (abi : Publication p d)
include abi

private theorem rule : Needs (calls observe d p policy) (invoke r.target) (entered id_ w policy)
    (fun xs tag slots => Checks id_ w xs ∧ tag = status w ∧ slots = reply id_ tag (selected r.poll.hit r.poll.miss tag)) := by
  intro xs tag slots got
  rw [call r.child r.ordinary] at got
  obtain ⟨read_,eq,ret⟩ := r.poll.ran (w := w) (id_ := id_) abi got
  change Prefix (inputs_ _ _ _ _ (status w)) _ at ret
  rw [←eq] at ret
  have log : Checks id_ w (xs++[]) := by simpa using read_
  refine ⟨typed ret,?_⟩
  cases tag <;> exact ⟨log,eq,output_ ret⟩

theorem Closure.run (path : visit d p policy q (args (job w) id_) log tag out) :
    Checks id_ w log ∧ tag = status w ∧ Prefix (reply id_ tag (selected r.poll.hit r.poll.miss tag)) out := by
  have need := rule r abi (w := w) (id_ := id_) (policy := policy)
  rw [←r.same] at need
  obtain ⟨_,_,_,_,rfl,⟨read_,ok,rfl⟩,rfl,rfl,see⟩ := r.plan.follows (e := entered id_ w policy) need path
  rw [List.append_nil]
  exact ⟨read_,ok,see⟩

end Vive.Core.Reference.Library.TaskPair.Cooperative
