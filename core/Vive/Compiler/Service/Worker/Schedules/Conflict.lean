-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Schedules.Results

/-!
# Two native worker orders with different reports

A concrete pair of completed schedules can refute all-order agreement.
The checker records the parsed service caller and both executions
on that translation unit.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open Core
open Runtime.Service (RunOptions)
open C.Service (Response)
variable {c : Product p trusted opts}

def observation (c : Product p trusted opts) (body : C.Service.Wrapper) (cfg : RunOptions)
    (ticks : List Nat) : Answer :=
  Worker.target (actual (order (fun i => ticks[i]?.getD 0)) c.unit) body cfg ticks.length

structure Conflict (c : Product p trusted opts) (cfg : RunOptions) (left right : List Nat)
    extends Wrapper.Image c.unit c.workers true where
  first : Response
  second : Response
  got : observation c body cfg left = .ok (some first)
  other : observation c body cfg right = .ok (some second)
  different : first ≠ second

def conflict (c : Product p trusted opts) (cfg : RunOptions) (left right : List Nat) :
    Result (Conflict c cfg left right) := do
  let image ← Wrapper.read c.unit c.workers true
  match l : observation c image.body cfg left, r : observation c image.body cfg right with
  | .ok (some a),.ok (some b) =>
    if diff : a ≠ b then return ⟨image,a,b,l,r,diff⟩
    else throw "the two native schedules publish the same response"
  | .error msg,_ | _,.error msg => throw msg
  | _,_ => throw "an observation requires a completed native schedule"

private theorem unique (cert : Certificate c) (ok : C.Service.Body.Scheduling.Resolved
    (C.Service.Body.Parser.translation c.unit) cfg cert.body wanted cert.budget)
    (h : observation c cert.body cfg ticks = .ok (some x)) : wanted = some x := by
  obtain ⟨w,returned,reply⟩ := Worker.received h
  obtain ⟨done,ret,eq⟩ := ok.completed returned
  simp [ret,Except.map] at reply
  exact eq.trans (congrArg some reply)

theorem Conflict.refutes (w : Conflict c cfg left right) : ¬Nonempty (Certificate c) := by
  rintro ⟨cert⟩
  obtain ⟨_,_,ok⟩ := cert.works cfg
  have shape := Option.some.inj (w.shape.symm.trans cert.shape)
  have one := w.got
  have two := w.other
  rw [shape] at one two
  exact w.different (Option.some.inj ((unique cert ok one).symm.trans (unique cert ok two)))

end Vive.Compiler.Service.Worker.Schedules
