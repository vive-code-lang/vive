-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Execution
import Vive.C.Sync.Carried.Typed.Supply
import Vive.Core.Native.ObjectC.Buffers.Policy

/-! Relate the typed reservation policy to the physical allocation hook for one element of the parsed type. The requested size fits size_t because the count is one. An existing caller policy can agree with the allocation, and every observed choice induces a policy that does agree. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}
open Core.Native.ObjectC.Buffers (Provision observed available status)

def Agreed (r : Role) (e : Choices) (pol : Core.RunPolicy) (m : Memory) (bytes : UInt64) :=
  r = .create → Provision e.alloc pol m 1 bytes

def policy (e : Choices) (m : Memory) (bytes : UInt64) := observed e.alloc m 1 bytes

theorem agreed : Agreed r e (policy e m bytes) m bytes := fun _ => available ..

private theorem align (supply : Provision e.alloc pol m 1 bytes) : (Core.Reference.request pol m 1).1 = e.data.isSome := by
  have eq := status supply
  change _ = (Core.Reference.request pol m 1).1 at eq
  rw [←eq]
  have fits : bytes.toNat < 2^64 := UInt64.toNat_lt bytes
  simp [Resources.Growth.plan,Resources.Growth.call,Resources.Growth.vacant,fits,Choices.alloc]

theorem funded (supply : Agreed s.role e pol m bytes) (ok : s.ready e x h old) :
    Typed.Funded s.role s.decision pol m := by
  intro role
  rw [align (supply role)]
  have alloc := ok.2.2
  cases s <;> try contradiction
  · rw [alloc]; rfl
  all_goals rw [alloc.1]; rfl

end Vive.C.Sync.Carried
