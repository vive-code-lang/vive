-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Attempt
import Vive.Core.Reference.Library.TaskGroup.Lane.Slots

/-! Read a returned callback frame and package its tagged
    payload. A failing attempt appends the raw atomic
    signal after the callback's own effects. -/
namespace Vive.Core.Reference.Library.TaskPair

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark observe quiet Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)
open TaskGroup.Lane (arg)
open TaskGroup.Scheduled (signalled)
open Dialogue.Scheduled (call)
variable {q : CheckedProc} {d : Driver σ} {e : Env}

private theorem layout (h : Prefix (reply key_ ok v) out) : (work.on ok).holds vals out := by
  cases ok
  all_goals
    intro i hi
    change i < 4 at hi
    rw [h.read i hi]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

private theorem key (h : Prefix (reply k ok v) (e.values n)) : some (arg e n 1) = packed k := by
  cases ok <;> simp only [arg,h.read 1 (by change 1<4; decide)] <;> rfl

private theorem payload (h : Prefix (reply k ok v) (e.values n)) :
    arg e n (if ok then 2 else 3) = v := by
  cases ok
  · simp only [arg,Bool.false_eq_true,↓reduceIte,h.read 3 (by change 3<4; decide)]; rfl
  · simp only [arg,↓reduceIte,h.read 2 (by change 2<4; decide)]; rfl

private theorem packet (h : Prefix (reply k ok v) (e.values n)) :
    e.slots #[.vacant,itemAt n 1,code n ok] = result k ok v := by
  change #[none,some (arg e n 1),some (outcome ok (arg e n (if ok then 2 else 3)))] = _
  rw [key h,payload h]
  rfl

def Received (a : Attempt p q) (d : Driver σ) (policy : RunPolicy) (job : Value) (id_ : UInt64)
    (log : List Mark) (ok : Bool) (key_ : UInt64) (v : Value) :=
  ∃ xs, Callback a.method d policy job id_ xs ok key_ v ∧ log = xs ++ request key_ ok

def answer (a : Attempt p q) (d : Driver σ) (policy : RunPolicy) (job : Value) (id_ : UInt64)
    (log : List Mark) (tag : Bool) (out : Slots) :=
  tag = true ∧ ∃ ok k v, out = result k ok v ∧ Received a d policy job id_ log ok k v

def initial (job : Value) (id_ : UInt64) (policy : RunPolicy) := Env.initial (attempt job id_) {} policy

variable (a : Attempt p q) (abi : Publication p d) (valid : Accepts a.method d policy job id_)
include abi valid

private theorem rule :
    Needs (calls observe d p policy) (.of (body a.callback a.cancel)) (initial job id_ policy)
      (answer a d policy job id_) := by
  intro xs ok out ran
  rw [call a.method a.ordinary] at ran
  obtain ⟨k,v,h⟩ := valid _ _ _ ran
  have worker : Callback a.method d policy job id_ xs ok k v := ⟨out,ran,h⟩
  let e := (initial job id_ policy).bind out {}
  have data_ : Prefix (reply k ok v) (e.values 0) := h
  refine ⟨layout h,?_⟩
  cases ok
  · intro log tag slots called
    have signal_ : e.slots #[itemAt 0 1] = #[packed k] := congrArg (fun x => #[x]) (key data_)
    change calls _ _ _ _ _ (e.slots _) _ _ _ at called
    rw [signal_,call a.issue.toMethod a.issue.ordinary] at called
    obtain ⟨rfl,seen,rfl⟩ := signalled abi a.issue a.issued called
    refine ⟨?_,rfl,false,k,v,?_,xs,worker,rfl⟩
    · change (TaskGroup.Lane.check.on true).holds (e.slots _) slots
      rw [signal_]
      exact TaskGroup.Lane.checkProfile (id := ⟨0,k⟩) seen
    · exact packet (e := e.bind slots {}) (n := 1) h
  · exact ⟨rfl,true,k,v,packet data_,xs,worker,rfl⟩

theorem Attempt.responded (ran : visit d p policy q (attempt job id_) log tag out) :
    tag = true ∧ ∃ ok k v, Prefix (result k ok v) out ∧ Received a d policy job id_ log ok k v := by
  have step := rule a abi valid
  rw [←a.same] at step
  obtain ⟨xs,ys,b,slots,rfl,⟨rfl,ok,k,v,rfl,receipt⟩,rfl,yes,seen⟩ := a.plan.follows (e := initial job id_ policy) step ran
  rw [List.append_nil]
  exact ⟨yes,ok,k,v,seen,receipt⟩

end Vive.Core.Reference.Library.TaskPair
