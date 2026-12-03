-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Intervals
import Vive.Compiler.Correspondence.Tasks.Partition.Start

/-! S-TASK-002. A certificate reads the selected procedure graph and
    validates each binary partition helper, its dispatch gate, the
    child symbol, the view operand and the forwarded pivot words.
    The proof follows the real Reference scheduler from this helper.
    It specifies the preflight, refusal and the issued byte views. -/
namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

def allocated (front : Option Job) (views : List ByteView) (last : ByteView) :=
  if front.isSome then views ++ [last] else views

/-- Every worker is at its original entry. Its descriptor has the
    right region, length and observable address. Over all workers
    each physical byte of the parent occurs exactly once. -/
def Issued (parent : ByteView) (jobs : List Job) (foreground : Option Job)
    (intervals : List Interval) (remaining : Option Interval) (task : Scheduler.Task) :=
  ∃ views last, Started last foreground jobs views task ∧ Slices parent intervals views ∧
    Remainder parent last remaining ∧ ∀ r i,
      (allocated foreground views last).countP (owns r i) = if includes parent r i then 1 else 0

/-- The launcher implements the intended interval tiling with a
    schedule that issues all jobs in lexical order before stepping
    their bodies. Every job receives its own absolute interval.
    A foreground gets the remaining interval, or the last launch
    consumes the entire remainder when the foreground is idle. -/
theorem Tree.delivers {foreground : Option Job} (tree : Tree p dir jobs foreground proc argc)
    (range : Tiles dir 0 parent.length intervals remaining)
    (agrees : foreground.isSome = remaining.isSome)
    (inputs : Inputs jobs foreground argc parent args (intervals.map (threshold dir)))
    (size : parent.length < UInt64.size) (allowed : policy.admitParallel) :
    ∃ task w,
      Interleaving.Schedule.run p cfg policy (.active (original proc args stack banks saved)) world
        (List.replicate (5*jobs.length) 0) = .ok (task,w) ∧
      Issued parent jobs foreground intervals remaining task ∧ tree.received args task ∧ w.memory = world.memory := by
  obtain ⟨views,last,parts,slices,end_⟩ := range.parts (Represents.self parent) (fun _ => rfl)
  obtain ⟨task,w,ran,issued,received,mem⟩ := tree.launchInputs (cfg := cfg) (stack := stack) (banks := banks)
    (saved := saved) (world := world) size parts inputs allowed
  refine ⟨task,w,ran,⟨views,last,issued,slices,end_,?_⟩,received,mem⟩
  intro r i
  rw [allocated,agrees]
  cases remaining
  · exact parts.exhausted end_
  · exact parts.count

theorem Tree.realizes {foreground : Option Job} (tree : Tree p dir jobs foreground proc argc)
    (range : Tiles dir 0 parent.length intervals remaining)
    (agrees : foreground.isSome = remaining.isSome)
    (inputs : Inputs jobs foreground argc parent args (intervals.map (threshold dir)))
    (size : parent.length < UInt64.size) (allowed : policy.admitParallel) :
    ∃ task w,
      Interleaving.Schedule.run p cfg policy (.active (original proc args stack banks saved)) world
        (List.replicate (5*jobs.length) 0) = .ok (task,w) ∧
      Issued parent jobs foreground intervals remaining task ∧ w.memory = world.memory := by
  obtain ⟨task,w,ran,issued,_,mem⟩ := tree.delivers (cfg := cfg) (world := world) (stack := stack) (banks := banks)
    (saved := saved) range agrees inputs size allowed
  exact ⟨task,w,ran,issued,mem⟩

end Vive.Compiler.Correspondence.Tasks.Partition
