-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Scheduler
import Group

namespace FifoGroup.Controls
open Vive Language Standard

/-- A parked scheduler choice can coexist with a different ready worker. -/
structure PollWitness (p : Vive.Model.Scheduler.Checked) (e : Vive.Model.Scheduler.Executable p) where
  before : List (Turn Event)
  midway : Config
  poll : Turn Event
  ready : Turn Event
  reached : run (runtime 1 ticket) p.image (initial e 0).1 (initial e 0).2 before = some midway
  unfinished : midway.1.result? = none
  fixed : tick p.image midway poll = some midway
  alternative : ∃ d, tick p.image midway ready = some d ∧ d ≠ midway
  admitted : check p e 14 = .admitted

theorem unfair_polls {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p}
    (w : PollWitness p e) (n : Nat) :
    run (runtime 1 ticket) p.image w.midway.1 w.midway.2 (List.replicate n w.poll) = some w.midway :=
  repeat_poll w.fixed n

private def split (p : Vive.Model.Scheduler.Checked) (e : Vive.Model.Scheduler.Executable p) : Option (PollWitness p e) :=
  let before := List.replicate 3 (sample [] true true true)
  let poll := sample [false] true true true
  let ready := sample [true] true true true
  match accepted : check p e 14 with
  | .admitted =>
    match reached : run (runtime 1 ticket) p.image (initial e 0).1 (initial e 0).2 before with
    | none => none
    | some c =>
      if pending : c.1.result? = none then
        if fixed : tick p.image c poll = some c then
          match next : tick p.image c ready with
          | none => none
          | some d => if changed : d ≠ c then
              some ⟨before,c,poll,ready,reached,pending,fixed,⟨d,next,changed⟩,accepted⟩ else none
        else none
      else none
  | _ => none

private def existingSplit := (do
  let p ← (Compiler.fromSource (include_str "../../../bench/native/channel-stream.vive") >>= Compiler.Scheduler.project).toOption
  let e ← (Vive.Model.Scheduler.checkExecutable p).toOption
  return (split p e).isSome) == some true

#guard existingSplit
end FifoGroup.Controls

#print axioms FifoGroup.Controls.unfair_polls

