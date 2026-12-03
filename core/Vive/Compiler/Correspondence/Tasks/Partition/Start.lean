-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Captures
import Vive.Core.Reference.Interleaving.Context

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

open Scheduler (Activation Task)
open Interleaving (ongoing)
open Interleaving.Schedule (run run_append)

/-- With a live left subtree and a parked right child, tick zero
    descends into the left subtree at every level. -/
private theorem zero (alive : ongoing current)
    (step : Scheduler.step p cfg policy 0 w current = .ok (next,v)) :
    Scheduler.step p cfg policy 0 w (.joining a site cut current (.active sibling)) =
      .ok (.joining a site cut next (.active sibling),v) := by
  have eq : Scheduler.step p cfg policy 0 w (.joining a site cut current (.active sibling)) =
      (do let (x,r) ← Scheduler.step p cfg policy 0 w current
          return (.joining a site cut x (.active sibling),r)) := by
    cases current <;> first | contradiction | rfl
  rw [eq,step]
  rfl

private theorem running (ok : run p cfg policy current w ticks = .ok (last,v)) (live : ongoing last) :
    ongoing current := by
  cases current with
  | returned =>
    rw [Interleaving.Schedule.idle] at ok
    cases ok
    contradiction
  | active | joining => rfl

theorem under_join (ok : run p cfg policy current w (List.replicate k 0) = .ok (last,v)) (live : ongoing last) :
    run p cfg policy (.joining a site cut current (.active sibling)) w (List.replicate k 0) =
      .ok (.joining a site cut last (.active sibling),v) := by
  induction k generalizing current w with
  | zero => cases ok; rfl
  | succ k ih =>
    have cur := running ok live
    obtain ⟨⟨_,_⟩,step,more⟩ := Result.bind_ok ok
    rw [List.replicate_succ,run,zero cur step]
    exact ih more

/-- A worker at its entry instruction with the assigned view in
    the argument slot named by the source call. -/
structure Waiting (job : Job) (window : ByteView) (a : Activation) : Prop where
  worker : Names job a.frame.proc
  pc : a.frame.pc = 0
  capture : a.frame.slots[job.slot]? = some (view window)

/-- The launch tree before any leaf has executed. The right child
    at each gate is the next lexical launch. Its sibling subtree
    ends in the foreground or the empty helper. -/
inductive Started (last : ByteView) : Option Job → List Job → List ByteView → Task → Prop where
  | idle (ready : a.frame.pc = 0 ∧ a.frame.proc.code[0]? = some (.ret true)) :
    Started last none [] [] (.active a)
  | front (target : Waiting j last a) : Started last (some j) [] [] (.active a)
  | fork (first : Waiting job part arm) (tail : Started last front jobs views left_) :
    Started last front (job :: jobs) (part :: views) (.joining a site cut left_ (.active arm))

variable {front : Option Job}

private theorem Started.live (h : Started last front jobs views task) : ongoing task := by cases h <;> rfl

/-- Select the left continuation of each join to launch every
    child before scheduling any worker body. Each gate needs five
    visits, and the launch phase preserves the complete memory. -/
theorem Tree.launchInputs (shape : Tree p dir jobs front q argc) (bounds : root.length < UInt64.size)
    (parts : Parts dir root pivots views last) (inputs : Inputs jobs front argc root args pivots)
    (allowed : policy.admitParallel) :
    ∃ active w, run p cfg policy (.active (original q args stack banks saved)) world
        (List.replicate (5*jobs.length) 0) = .ok (active,w) ∧
      Started last front jobs views active ∧ shape.received args active ∧ w.memory = world.memory := by
  induction shape generalizing root args pivots views last world stack banks saved with
  | idle ready =>
    have len := inputs.count
    cases pivots <;> simp at len
    cases parts
    exact ⟨_,_,rfl,.idle ⟨rfl,ready⟩,Tree.receivedIdle ready,rfl⟩
  | front target =>
    have len := inputs.count
    cases pivots <;> simp at len
    cases parts
    exact ⟨_,_,rfl,.front ⟨target,rfl,entered (inputs.storage _ rfl)⟩,Tree.receivedFront target,rfl⟩
  | more g target captured root_ cuts subtree ih =>
    have len := inputs.count
    cases pivots with
    | nil => simp at len
    | cons pivot remaining =>
      cases parts with
      | child fits next =>
        obtain ⟨rest,width,rfl⟩ := inputs.extract
        cases width
        obtain ⟨parked,lb,rb,v,entered_,initial⟩ := g.launched (cfg := cfg) (world := world)
          (stack := stack) (banks := banks) (saved := saved) (i := 0) (j := 0) (m := 0) (n := 0) (k := 0)
          bounds fits allowed
        obtain ⟨leaves,w,run_,children,payloads,store⟩ := ih (world := v) (stack := []) (banks := lb) (saved := [])
          (Nat.lt_of_le_of_lt (remainder fits) bounds) next (Inputs.next g root_ cuts inputs)
        let child := original g.child.proc (g.childArgs root pivot rest) [] rb []
        have chosen := under_join (a := parked) (site := g.site) (cut := Interleaving.plainCut) (sibling := child)
          run_ children.live
        have view_ := entered (q := g.child.proc) (g.childWindow (parent := root) (pivot := pivot) (rest := rest) captured)
        refine ⟨.joining parked g.site Interleaving.plainCut leaves (.active child),w,?_,
          .fork ⟨target,rfl,view_⟩ children,Tree.receivedFork payloads,store.trans initial⟩
        simp only [List.length_cons,Nat.mul_succ]
        rw [show List.replicate (_ + 5) 0 = [0,0,0,0,0] ++ List.replicate _ 0 from rfl,run_append,entered_]
        exact chosen

theorem Tree.launch (shape : Tree p dir jobs front q argc) (bounds : root.length < UInt64.size)
    (parts : Parts dir root pivots views last) (inputs : Inputs jobs front argc root args pivots)
    (allowed : policy.admitParallel) :
    ∃ active w, run p cfg policy (.active (original q args stack banks saved)) world
        (List.replicate (5*jobs.length) 0) = .ok (active,w) ∧
      Started last front jobs views active ∧ w.memory = world.memory := by
  obtain ⟨active,w,run_,tasks,_,memory⟩ := shape.launchInputs (cfg := cfg) (stack := stack) (banks := banks)
    (saved := saved) (world := world) bounds parts inputs allowed
  exact ⟨active,w,run_,tasks,memory⟩

end Vive.Compiler.Correspondence.Tasks.Partition
