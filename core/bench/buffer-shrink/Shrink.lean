import Vive.Values.Reference.Operations

namespace Vive.Std.BufferShrink
open Vive.Values Vive.Values.Reference

private def backing (cap : Nat) (live : Array Value) : Slots := #[some (.buffer cap live)]
private def room (policy : RunPolicy) (mem : Memory) (target : Nat) : Bool :=
  mem.held + target ≤ policy.maxElements && policy.denyAttempt != some mem.attempts

private def requestPrefix (policy : RunPolicy) (mem : Memory) (target : Nat) : Bool × Memory :=
  if target == 0 then (true, mem) else
    let allowed := room policy mem target
    (allowed, { mem with attempts := mem.attempts + 1, held := if allowed then mem.held + target else mem.held })

private theorem step (policy : RunPolicy) (mem : Memory) (old : Nat) (live : Array Value) (floor : UInt64) :
    let target := max live.size floor.toNat
    let slots := backing old live
    runOp policy slots mem (.shrinkTo 0 (.lit floor)) =
      if old ≤ target then .ok ⟨true, slots, mem⟩ else
        let (allowed, after) := requestPrefix policy mem target
        if !allowed then .ok ⟨false, slots, after⟩ else
          .ok ⟨true, slots.set! 0 (some (.buffer target live)), { after with held := after.held - old }⟩ := by
  rfl

theorem no_contraction (policy : RunPolicy) (mem : Memory) (old : Nat) (live : Array Value) (floor : UInt64)
    (h : old ≤ max live.size floor.toNat) :
    runOp policy (backing old live) mem (.shrinkTo 0 (.lit floor)) =
      .ok ⟨true, backing old live, mem⟩ := by
  rw [step]
  simp [h]

theorem refused_keeps_backing (policy : RunPolicy) (mem : Memory) (old : Nat) (live : Array Value) (floor : UInt64)
    (shrinks : ¬old ≤ max live.size floor.toNat) (positive : max live.size floor.toNat ≠ 0)
    (denied : room policy mem (max live.size floor.toNat) = false) :
    runOp policy (backing old live) mem (.shrinkTo 0 (.lit floor)) =
      .ok ⟨false, backing old live, { mem with attempts := mem.attempts + 1 }⟩ := by
  rw [step]
  simp [shrinks, requestPrefix, positive, denied]

theorem accepted_keeps_prefix (policy : RunPolicy) (mem : Memory) (old : Nat) (live : Array Value) (floor : UInt64)
    (shrinks : ¬old ≤ max live.size floor.toNat) (positive : max live.size floor.toNat ≠ 0)
    (allowed : room policy mem (max live.size floor.toNat) = true) :
    let target := max live.size floor.toNat
    runOp policy (backing old live) mem (.shrinkTo 0 (.lit floor)) =
      .ok ⟨true, backing target live, { mem with attempts := mem.attempts + 1, held := mem.held + target - old }⟩ := by
  rw [step]
  simp [shrinks, requestPrefix, positive, allowed, backing]

theorem release_empty (policy : RunPolicy) (mem : Memory) (old : Nat) (occupied : 0 < old) :
    runOp policy (backing old #[]) mem (.shrinkTo 0 (.lit 0)) =
      .ok ⟨true, backing 0 #[], { mem with held := mem.held - old }⟩ := by
  rw [step]
  simp [requestPrefix, backing, Nat.not_le_of_gt occupied]

#print axioms no_contraction
#print axioms refused_keeps_backing
#print axioms accepted_keeps_prefix
#print axioms release_empty
end Vive.Std.BufferShrink
