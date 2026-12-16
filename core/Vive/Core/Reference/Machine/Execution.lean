-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operations
import Vive.Core.Cleanup.Order

/-! Step and execute checked procedure frames, including calls, returns, and fault unwinding. -/
namespace Vive.Core

namespace Reference.Machine

structure Frame where
  proc : CheckedProc
  pc : Nat
  slots : Slots

structure Continuation where
  caller : Frame
  args : List Nat
  parents : List (Nat × ByteView)
  yes : Nat
  no : Nat

/-- Suspend the caller after preflight. The passed slots become vacant.
    The continuation keeps both return edges and the original window parents. -/
@[inline] abbrev Frame.save (f : Frame) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) : Continuation :=
  let slots := moveArgs f.slots args
  ⟨{f with slots},args,parents,yes,no⟩

/-- Restore the window parents before publishing returned slots in argument order. -/
@[inline] abbrev Continuation.resume (k : Continuation) (ok : Bool) (returned : Slots) : Frame :=
  let slots := restoreArgs k.caller.slots k.args (restoreParents k.parents returned)
  {k.caller with pc := if ok then k.yes else k.no,slots}

def findProc (p : Checked) (name : String) : Result CheckedProc :=
  match p.findProc? name with
  | some proc => .ok proc
  | none => throw s!"unknown procedure '{name}'"

def frame (p : CheckedProc) (args : Slots) : Frame :=
  ⟨p, 0, entrySlots p args⟩

inductive Stop where
  | returned (ok : Bool) (slots : Slots)
  | fault (message : String)

/-- A fault skips both continuations. Only this descent uses the registered
    destruction order. Slots transferred to the callee are already vacant. -/
def Frame.unwinding (f : Frame) : Frame :=
  {f with slots := Cleanup.orderedSlots (f.proc.prioritiesAt f.pc) f.slots}

abbrev Continuation.unwinding (k : Continuation) := k.caller.unwinding

/-- After the current frame, a fault visits saved callers from nearest to oldest. -/
@[inline] abbrev unwindStack (stack : List Continuation) (mem : Memory) : Memory :=
  stack.foldl (fun m k => releaseSlots k.unwinding.slots m) mem

inductive Next where
  | stop (out : Stop) (mem : Memory)
  | next (frame : Frame) (stack : List Continuation) (mem : Memory)

@[noinline, simp] private def advanceOp (policy : RunPolicy) (f : Frame) (stack : List Continuation)
    (mem : Memory) (op : Op) (yes no : Nat) : Result Next := do
  let e ← runOp policy f.slots mem op
  return .next { f with pc := if e.ok then yes else no, slots := e.slots } stack e.mem

/-- One actual machine instruction. The interpreter and the history proof
    use this same successor, including return writes and fault cleanup. -/
@[inline] def advance (p : Checked) (policy : RunPolicy) (f : Frame)
    (stack : List Continuation) (mem : Memory) : Result Next := do
  let some instr := f.proc.code[f.pc]? | throw s!"reference: missing instruction at {f.pc}"
  match instr with
  | .fault =>
    let mem := unwindStack stack (releaseSlots f.unwinding.slots mem)
    let loc := (f.proc.decl.body[f.pc]?.map (·.location)).getD f.proc.decl.location
    return .stop (.fault s!"{loc}: fault in procedure '{f.proc.decl.sourceName}'") mem
  | .ret ok =>
    match stack with
    | [] => return .stop (.returned ok f.slots) mem
    | k :: rest => return .next (k.resume ok f.slots) rest mem
  | .jump pc => return .next { f with pc } stack mem
  | .step (.call name _ args windows) yes no =>
    let some (values, parents) ← prepareCall f.slots args windows | return .next { f with pc := no } stack mem
    let callee ← findProc p name
    if callee.decl.nativeLeaf.isSome then
      throw s!"reference execution does not support trusted foreign leaf '{name}'"
    let k := f.save args parents yes no
    return .next (frame callee values) (k :: stack) mem
  | .step op yes no => advanceOp policy f stack mem op yes no

def exec (p : Checked) (policy : RunPolicy) :
    Nat → Frame → List Continuation → Memory → Result (Stop × Memory)
  | 0, _, _, _ => throw "value execution exhausted its instruction fuel"
  | fuel+1, f, stack, mem => do
    match ← advance p policy f stack mem with
    | .stop out final => return (out,final)
    | .next next rest final => exec p policy fuel next rest final

end Reference.Machine

end Vive.Core
