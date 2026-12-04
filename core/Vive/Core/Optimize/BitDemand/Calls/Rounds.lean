-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Network

namespace Vive.Core.BitDemand.Calls

abbrev Masks := Array Mask

structure Outputs where
  success : Masks
  refusal : Masks
  deriving BEq, Inhabited

abbrev Results := Std.HashMap String Outputs

def Outputs.mask (out : Outputs) (ok : Bool) (i : Nat) := (if ok then out.success else out.refusal)[i]!

def merge (a b : Masks) : Masks := a.mapIdx fun i n => n ||| b[i]!

structure Queue where
  items : List String
  queued : Members

@[inline] def Queue.push (q : Queue) (name : String) :=
  if q.queued.contains name then q else ⟨name :: q.items,q.queued.insert name⟩

structure Round (g : Checked) (fs : Formals) where
  queue : Queue
  inputs : Inputs := {}
  outputs : Results := {}
  budget : Nat := 0
  plans : Collected g fs := .empty

def external (net : Network g) (name : String) :=
  net.graph.exposed.contains name || !(net.graph.callers.contains name)

@[inline] def allocate (net : Network g) (s : Round g fs) (name : String) : Round g fs :=
  let p := net.workers.get! name
  let n := p.decl.args.length
  let m : Masks := Array.replicate n (if external net name then 0xffffffffffffffff else 0)
  {s with inputs := s.inputs.insert name (Array.replicate n 0)
          outputs := s.outputs.insert name ⟨m,m⟩
          budget := s.budget + 12*p.code.size}

def begin (net : Network g) (fs : Formals) : Round g fs :=
  let todo := net.active.toList
  todo.foldl (allocate net) {queue := ⟨todo,net.active⟩}

@[inline] def report (net : Network g) (s : Round g fs) (name : String) :=
  let out := s.outputs.get! name
  observe (net.workers.get! name) (fs name) s.inputs out.mask (net.wide.contains name)

private theorem proposed (net : Network g) (s : Round g fs) (name : String) : Issued g fs name (report net s name).plan := by
  unfold report
  rw [net.source]
  exact .observed ..

/-- Growing the bits needed at entry schedules callers for another
analysis. Growing a requested exit schedules the callee. -/
@[inline] def notify (net : Network g) (inputs : Inputs) (name : String) (args : Masks) : Inputs × List String :=
  let need := merge (inputs.get! name) args
  if need != inputs.get! name then (inputs.insert name need,net.graph.callers.getD name []) else (inputs,[])

@[inline] def publish (s : Results × List String) (site : OutputUse) : Results × List String :=
  let old := s.1.get! site.callee
  let more : Outputs := ⟨merge old.success site.onSuccess,merge old.refusal site.onRefusal⟩
  if more != old then (s.1.insert site.callee more,site.callee :: s.2) else s

@[inline] def visit (net : Network g) (s : Round g fs) (name : String) (rest : List String) : Round g fs :=
  let summary := report net s name
  let plans := if net.wide.contains name then s.plans.insert name summary.plan (proposed net s name) else s.plans
  let (inputs,again) := notify net s.inputs name summary.arguments
  let (outputs,next) := summary.calls.foldl publish (s.outputs,again)
  let queue := next.foldl Queue.push ⟨rest,s.queue.queued.erase name⟩
  ⟨queue,inputs,outputs,s.budget-(net.workers.get! name).code.size,plans⟩

def stabilize (net : Network g) (s : Round g fs) : Option (Round g fs) :=
  match s.queue.items with
  | [] => some s
  | name :: rest =>
    if (net.workers.get! name).code.size > s.budget then none
    else stabilize net (visit net s name rest)
partial_fixpoint

end Vive.Core.BitDemand.Calls
