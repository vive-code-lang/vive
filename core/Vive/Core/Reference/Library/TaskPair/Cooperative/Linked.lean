-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Primary
import Vive.Core.Reference.Library.TaskPair.Cooperative.Capture

/-! Link the forwarding and polling callbacks of a cooperative
    pair. Their regular returns give the layouts consumed by
    the generic task_attempt theorem. -/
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

open Vive.Memory (Interleave)
variable {pair_ : Pair p q} {x y : UInt64}

structure Linked (pair_ : Pair p q) where
  left : Primary p pair_.left.run_.method.proc
  right : Closure p pair_.right.run_.method.proc

def link? (pair_ : Pair p q) : Option (Linked pair_) := do
  return ⟨←primary? p pair_.left.run_.method.proc,←closure? p pair_.right.run_.method.proc⟩

def inputs_ (key x y : UInt64) := input key (job x) (job y)
def value (s : Linked pair_) (y : UInt64) := selected s.right.poll.hit s.right.poll.miss (status y)
def slots (s : Linked pair_) (key x y : UInt64) := output key (outcome (status x) (job x)) (outcome (status y) (value s y))

inductive History (s : Linked pair_) (key a b : UInt64) : List Mark → Bool → Slots → Prop
  | refused : History s key a b (scope key [] key) false (inputs_ key a b)
  | ran (observed : Checks key b check_) (order : Interleave (request key (status a)) (check_ ++ request key (status b)) both) :
    History s key a b (scope key both key) true (slots s key a b)

private theorem transport (one : Prefix (reply k ok v) out) (two : Prefix (reply id_ ok b) out) : k = id_ ∧ v = b := by
  have eq (i : Nat) (hi : i<4) : (reply k ok v)[i]! = (reply id_ ok b)[i]! :=
    (one.read i (by cases ok <;> exact hi)).symm.trans (two.read i (by cases ok <;> exact hi))
  have key_ := eq 1 (by decide)
  have value_ := eq (if ok then 2 else 3) (by cases ok <;> decide)
  cases ok <;> simp [reply,Cancellation.packed] at key_ value_ <;> exact ⟨key_,value_⟩

theorem Linked.left_ (s : Linked pair_) (h : Received pair_.left.run_ d policy (job x) id_ xs ok k v) :
    k = id_ ∧ ok = status x ∧ v = job x ∧ xs = request id_ (status x) := by
  obtain ⟨_,⟨_,ran,see⟩,rfl⟩ := h
  obtain ⟨rfl,eq,shape⟩ := s.left.run ran
  obtain ⟨rfl,rfl⟩ := transport see shape
  exact ⟨rfl,eq,rfl,congrArg (request _) eq⟩

variable (s : Linked pair_) (abi : Publication p d)
include abi

theorem Linked.right_ (h : Received pair_.right.run_ d policy (job y) id_ xs ok k v) :
    k = id_ ∧ ok = status y ∧ v = value s y ∧ ∃ log, Checks id_ y log ∧ xs = log ++ request id_ (status y) := by
  obtain ⟨_,⟨_,ran,see⟩,rfl⟩ := h
  obtain ⟨read_,eq,shape⟩ := s.right.run abi ran
  obtain ⟨same,payload⟩ := transport see shape
  subst k; subst ok; subst v
  exact ⟨rfl,rfl,rfl,_,read_,rfl⟩

theorem Linked.history (source_ : visit d p policy q (inputs_ id_ x y) xs tag output_) :
    ∃ out, History s id_ x y xs tag out ∧ Prefix out output_ := by
  have left : Accepts pair_.left.run_.method d policy (job x) id_ := fun _ _ _ ran => ⟨_,_,(s.left.run ran).2.2⟩
  have right : Accepts pair_.right.run_.method d policy (job y) id_ := fun _ _ _ ran => ⟨_,_,(s.right.run abi ran).2.2⟩
  obtain ⟨out,log,ret⟩ := pair_.journal abi left right source_
  refine ⟨out,?_,ret⟩
  cases log with
  | refused => exact .refused
  | both a b order =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := s.left_ a
    obtain ⟨rfl,rfl,rfl,_,checks,rfl⟩ := s.right_ abi b
    exact .ran checks order

end Vive.Core.Reference.Library.TaskPair.Cooperative
