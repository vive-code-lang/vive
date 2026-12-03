-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.State

/-! The local storage calls have explicit responses to allocation
    denial and success. Finishing a pool computes the staged
    indexed result and removes the pending arena. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Dialogue (Primitive)
open Claim (Request)

def box (v : Value) : Slots := #[some v]
def measured (x : Input) := box (.word x.count)
def held (x : Input) := box (descriptor x.pool)

def resultSlots (x : Input) := if x.direct.1 then box x.bare else measured x
def pendingSlots (x : Input) := if x.allocate.1 then held x else measured x
def pendingMemory (x : Input) := if x.allocate.1 then x.pending else x.allocate.2

theorem Input.length (x : Input) :
    runOp x.policy (box x.buffer) x.memory Primitive.length.code = .ok ⟨true,measured x,x.memory⟩ := rfl

theorem Input.directEffect (x : Input) :
    runOp x.policy (measured x) x.memory Primitive.initialize.code = .ok ⟨x.direct.1,resultSlots x,x.direct.2⟩ := by
  have raw : readArg (measured x) (.reg 0) = .ok x.count := rfl
  simp only [Primitive.code,runOp,raw,bind,Except.bind,x.count_nat,resultSlots,Input.direct]
  by_cases h : (Reference.request x.policy x.memory x.jobs.size).1 <;> simp [h,pure,Except.pure] <;> rfl

theorem Input.prepareEffect (x : Input) :
    runOp x.policy (measured x) x.provided Primitive.prepare.code = .ok ⟨x.allocate.1,pendingSlots x,pendingMemory x⟩ := by
  have raw : readArg (measured x) (.reg 0) = .ok x.count := rfl
  simp only [Primitive.code,runOp,destinationOp,raw,bind,Except.bind,x.count_nat,pendingSlots,pendingMemory,
    held,Input.pending,Input.pool,Input.allocate]
  cases Reference.request x.policy x.provided x.jobs.size with
  | mk ok mem => cases ok <;> rfl

theorem finishEffect (r : Request) : runOp r.policy (box (descriptor r.pool)) r.memory Primitive.finish.code =
    .ok ⟨true,box (published r),retire r⟩ := rfl

end Vive.Core.Reference.Library.TaskGroup.Group
