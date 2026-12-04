-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.BufferFactories
import Vive.Core.Native.ObjectC.Buffers.Execution
import ViveProofs.Renderer.Objects.Buffers.Growth

namespace ViveProofs.Renderer.Objects.Buffers
open Vive C.Resources Compiler.Rendered.BufferFactories Core.Native.ObjectC.Buffers
open Core.Reference (Memory)
open Growth (Completion Reallocator)

def effect (code : Script) (policy : Core.RunPolicy) (m : Memory) (alloc : Reallocator) (n : UInt64) : Completion :=
  let w := code.target.width
  let ok := succeeds code policy m n
  { output := if ok then some n else none
    requested := if code.active ∧ 0 < n.toNat ∧ n.toNat*w.toNat < 2^64 then some ⟨none,n*w,alloc none (n*w)⟩ else none
    freed := if ok then some ⟨Growth.delivered alloc n w,n.toNat⟩ else none }

theorem reservation_trace (a : Reallocator) (n w : UInt64) :
    (Growth.plan a Growth.vacant n w).request =
    if 0 < n.toNat ∧ n.toNat*w.toNat < 2^64 then some ⟨none,n*w,a none (n*w)⟩ else none := by
  by_cases nz : 0 < n.toNat <;> by_cases fit : n.toNat*w.toNat < 2^64 <;>
    simp [Growth.plan,Growth.vacant,Growth.call,show (n.toNat ≤ 0) = (¬0 < n.toNat) from propext Nat.not_lt.symm,nz,fit]

abbrev Authorizes (code : Script) (policy : Core.RunPolicy) (m : Memory) (alloc : Reallocator) (n : UInt64) :=
  code.active → Provision alloc policy m n code.target.width

abbrev Result (c : Certificate graph root name u) (policy : Core.RunPolicy) (m : Memory) (n : UInt64) :=
  let ok := succeeds c.script policy m n
  Core.Reference.Library.Returns graph policy (fuel c.script) (Core.Reference.Machine.frame c.original (start n)) m ok
    (fields n ok) (remaining c.script m n)

/-- The original selected graph and the parsed C worker both terminate.
    On success the returned capacity is the requested count and the
    payload is freed. The receipt gives every allocation attempt, even
    one returning null, and identifies the exact released pointer.
    The source keeps its held capacity and separately counts attempts. -/
theorem worker (c : Certificate graph root name u) (grow : Growth.checked header) (lib : Header.Checked header)
    (allocator : Authorizes c.script policy m alloc n) :
    Result c policy m n ∧ Factory.run u name header addr alloc n = some (effect c.script policy m alloc n) := by
  refine ⟨returned c.linked policy m n,?_⟩
  simp only [Factory.run,c.parsed,Option.bind]
  rw [c.script.estimate (linked c.linked) grow lib]
  cases reached : c.script.active with
  | false => simp [effect,succeeds,Factory.skipped,reached]
  | true =>
    have same := Core.Native.ObjectC.Buffers.status (allocator reached)
    simp only [Growth.summary,same,effect,succeeds,reached,allowed,Bool.true_and,true_and,
      reservation_trace,↓reduceIte]
    split <;> rfl

/-- For any allocator, an actual return of the source machine under
    an observed policy accounts for the resulting C call and trace. -/
theorem response (c : Certificate graph root name u) (grow : Growth.checked header) (lib : Header.Checked header)
    (alloc : Reallocator) (m : Memory) (n addr : UInt64) :
    ∃ policy, Result c policy m n ∧ Factory.run u name header addr alloc n = some (effect c.script policy m alloc n) :=
  ⟨observed alloc m n c.script.target.width,worker c grow lib fun _ => available ..⟩

end ViveProofs.Renderer.Objects.Buffers
