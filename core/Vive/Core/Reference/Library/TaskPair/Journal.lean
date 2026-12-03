-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Join
import Vive.Core.Reference.Interleaving.CallTree.Execution

/-! A returned cooperative pair either restores both jobs
    on dispatch refusal or publishes the two callbacks'
    own typed values, with one signal per failing attempt. -/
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
open TaskGroup.Scheduled (tokenClone tokenRelease)
variable {s : Pair p q} {id_ : UInt64}

open Interleaving.CallTree (Flow)
variable {a b : Value}
variable (s : Pair p q) (abi : Publication p d)
  (l : Accepts s.left.run_.method d policy a id_) (r : Accepts s.right.run_.method d policy b id_)

def entry (id_ : UInt64) (a b : Value) (policy : RunPolicy) := Env.initial (input id_ a b) {} policy

include abi l r

private theorem fork (first : First e 1 id_ a b) :
    Needs (calls observe d p policy) (launch s.b) e (prior (Journal s d policy id_ a b) [.atomic (.cloned id_)]) := by
  constructor
  · exact s.declined abi first .refused
  · intro u t left right xs ys merged one two order
    rw [first.children.1,call s.left.toMethod s.left.plain] at one
    rw [first.children.2,call s.right.toMethod s.right.plain] at two
    obtain ⟨rfl,x,i,v,found,work⟩ := s.left.run_.responded abi l one
    obtain ⟨rfl,y,j,w,found_,work_⟩ := s.right.run_.responded abi r two
    refine ⟨rfl,rfl,writes found,writes found_,?_⟩
    exact s.joined abi found found_ (.both work work_ order)

private theorem workflow :
    Needs (calls observe d p policy) (pair s.b) (entry id_ a b policy) (Journal s d policy id_ a b) := by
  intro log tag slots ran
  rw [call s.share.toMethod s.share.ordinary] at ran
  obtain ⟨rfl,copied,rfl⟩ := tokenClone abi s.share s.cloned ran
  exact ⟨TaskGroup.Workers.retainProfile copied,fork s abi l r rfl⟩

theorem Pair.journal (actual : visit d p policy q (input id_ a b) log tag slots) :
    ∃ out, Journal s d policy id_ a b log tag out ∧ Prefix out slots := by
  have rule := workflow s abi l r
  rw [←s.same] at rule
  obtain ⟨xs,ys,b,out,rfl,trace,rfl,rfl,see⟩ := s.plan.follows (e := entry id_ a b policy) rule actual
  rw [List.append_nil]
  exact ⟨out,trace,see⟩

theorem Pair.executed {root : Scheduler.Activation} (outer : root.stack = [])
    (frame : root.frame = Machine.frame q (input id_ a b))
    (run_ : Interleaving.Hosted.run d p cfg policy (.active root) (w,h) ticks admit =
      .ok (.returned (.returned tag slots) grants banks,v,k)) :
    ∃ xs out, Journal s d policy id_ a b xs tag out ∧ Prefix out slots ∧
      Interleaving.CallTree.Record observe d p cfg policy admit (.active root) w h ticks
        (.returned (.returned tag slots) grants banks) v k xs ∧ Flow observe d p policy w.memory h xs v.memory k := by
  obtain ⟨xs,history,tree,flow⟩ := (Interleaving.CallTree.executed outer observe).mp run_
  rw [frame] at tree
  obtain ⟨out,journal,seen⟩ := s.journal abi l r tree
  exact ⟨xs,out,journal,seen,history,flow⟩

end Vive.Core.Reference.Library.TaskPair
