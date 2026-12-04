-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Results
import Vive.Core.Reference.Primitive

namespace Vive.Core.Native.ObjectC.Buffers
open Reference
open C.Resources.Growth (Reallocator vacant plan)
variable {alloc : Reallocator} {policy : RunPolicy} {m : Memory} {n w : UInt64}

/-- Reference reserves element credits from the available budget.
    The number of previous attempts controls deterministic refusal. -/
def credit (policy : RunPolicy) (m : Memory) (n : Nat) :=
  m.held+n ≤ policy.maxElements ∧ policy.denyAttempt ≠ some m.attempts

/-- Conditions at the allocator boundary for a nonempty request.
    A permitted capacity must fit size_t in bytes. When the payload
    hook runs, its null or non-null response agrees with the budget
    and refusal policy. A zero count bypasses the hook. -/
structure Provision (alloc : Reallocator) (policy : RunPolicy) (m : Memory) (n w : UInt64) : Prop where
  extent : n.toNat ≠ 0 → credit policy m n.toNat → n.toNat*w.toNat < 2^64
  response : n.toNat ≠ 0 → n.toNat*w.toNat < 2^64 → ((alloc none (n*w)).isSome ↔ credit policy m n.toNat)

def observed (alloc : Reallocator) (m : Memory) (n w : UInt64) : RunPolicy :=
  {maxElements := m.held+n.toNat,
   denyAttempt := if n.toNat*w.toNat < 2^64 && (alloc none (n*w)).isSome then none else some m.attempts}

/-- Every observed allocation result, including the size refusal,
    has a policy for the same one-request execution. -/
theorem available (alloc : Reallocator) (m : Memory) (n w : UInt64) : Provision alloc (observed alloc m n w) m n w := by
  constructor
  · intro _ ok
    simp [credit,observed] at ok
    exact ok.1
  · intro _ fit
    cases result : alloc none (n*w) <;> simp_all [credit,observed]

theorem permits : (Reference.request policy m n.toNat).1 ↔ n.toNat = 0 ∨ credit policy m n.toNat := by
  unfold Reference.request credit
  split <;> simp_all

theorem status (h : Provision alloc policy m n w) :
    (plan alloc vacant n w).published.isSome = (Reference.request policy m n.toNat).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [C.Resources.Growth.outcome,permits]
  by_cases empty : n.toNat = 0
  · simp [empty]
  simp only [empty,false_or]
  constructor
  · exact fun ⟨fit,ok⟩ => (h.response empty fit).mp ok
  · intro credit_
    have fit := h.extent empty credit_
    exact ⟨fit,(h.response empty fit).mpr credit_⟩

def finalMemory (m : Memory) (n : Nat) := if n = 0 then m else {m with attempts := m.attempts+1}

/-- An initialized empty buffer followed by its release restores
    all credits. The same final ledger is produced by refusal. -/
theorem released (policy : RunPolicy) (m : Memory) (n : Nat) :
    let (ok,next) := Reference.request policy m n
    (if ok then release (.buffer n #[]) next else next) = finalMemory m n := by
  by_cases z : n = 0
  · simp [Reference.request,finalMemory,z,release]
  by_cases bound : m.held+n ≤ policy.maxElements <;>
    by_cases yes : policy.denyAttempt = some m.attempts <;>
    simp [Reference.request,release,finalMemory,z,bound,yes]

end Vive.Core.Native.ObjectC.Buffers
