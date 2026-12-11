-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution

namespace ViveProofs.Scheduling
open Vive.Core Reference
open Machine (Frame Continuation Next)
open Scheduler (Activation Task)

/-- Change program labels in an activation and its callers.
    Live slots, grants, bank numbers and reply data stay with
    their original owners. -/
structure Relabel where
  name : String → String
  proc : CheckedProc → CheckedProc
  header : ∀ q, (proc q).decl = {q.decl with name := name q.decl.name}

/-- A copied procedure has its own dispatch name. The projection
    retains the caller's positions and restores ordinary call targets. -/
def Copies.redirect (name : String → String) : IR.Instruction (Operation α β) → IR.Instruction (Operation α β)
  | .step (.call fn ts args ws) y n => .step (.call (name fn) ts args ws) y n
  | ins => ins

theorem Copies.redirect_id (i : Instr) : Copies.redirect id i = i := by
  cases i <;> try rfl
  case step op _ _ => cases op <;> rfl

namespace Relabel
variable (b : Relabel) {a : Activation}

def restore (name : String → String) (s : Parallel.Site) : Parallel.Site :=
  {s with left := {s.left with name := name s.left.name}, right := {s.right with name := name s.right.name}}

@[simp] theorem slots : entrySlots (b.proc q) args = entrySlots q args := by
  simp [entrySlots,b.header q]

def frame (f : Frame) := {f with proc := b.proc f.proc}
def caller (k : Continuation) := {k with caller := b.frame k.caller}
def stack (ks : List Continuation) := ks.map b.caller
def nextWith (memory : Memory → Memory) : Next → Next
  | .stop reason mem => .stop reason (memory mem)
  | .next f ks mem => .next (b.frame f) (b.stack ks) (memory mem)

abbrev next := b.nextWith id

def leaf (a : Activation) := {a with frame := b.frame a.frame,stack := b.stack a.stack}

def task : Task → Task
  | .active a => .active (b.leaf a)
  | .joining a site c l r => .joining (b.leaf a) (restore b.name site) c (task l) (task r)
  | .returned o hs bs => .returned o hs bs

def pair (v : Task × σ) := (b.task v.1,v.2)

@[simp] theorem stack_length (ks : List Continuation) : (b.stack ks).length = ks.length := by simp [stack]

theorem entry : Machine.frame (b.proc q) xs = b.frame (Machine.frame q xs) := by
  simp [Machine.frame,frame,b.slots]

def identity : Relabel := ⟨id,id,fun _ => rfl⟩

theorem identity_stack (ks) : identity.stack ks = ks := List.map_id ks

theorem identity_leaf (a) : identity.leaf a = a := by
  simp only [leaf,identity_stack]
  rfl

theorem identity_next (out) : identity.next out = out := by
  cases out <;> simp only [next,nextWith,identity_stack] <;> rfl

theorem identity_task (t) : identity.task t = t := by
  induction t <;> simp only [task,identity_leaf, *] <;> rfl

end Relabel

end ViveProofs.Scheduling
