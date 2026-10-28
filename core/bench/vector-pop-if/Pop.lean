import Vive.Values.Reference.Operations

namespace Vive.Std.VectorPopIf
open Vive.Values Vive.Values.Reference

private def backing (cap : Nat) (values : Array Value) (item : Option Value) : Slots :=
  #[some (.buffer cap values), item]

private theorem take_step (policy : RunPolicy) (mem : Memory) (cap : Nat) (values : Array Value) :
    let s := backing cap values none
    runOp policy s mem (.take 0 1) = (do
      let some tail := values.back? | return ⟨false, s, mem⟩
      return ⟨true, (s.set! 0 (some (.buffer cap values.pop))).set! 1 (some tail), mem⟩) := by
  rfl

private theorem put_step (policy : RunPolicy) (mem : Memory) (cap : Nat) (values : Array Value) (tail : Value) :
    runOp policy (backing cap values (some tail)) mem (.put 0 1) =
      if cap ≤ values.size then .ok ⟨false, backing cap values (some tail), mem⟩
      else .ok ⟨true, backing cap (values.push tail) none, mem⟩ := by
  rfl

/-- An empty vector reaches the ordinary refused exit without allocating. -/
theorem empty_refuses (policy : RunPolicy) (mem : Memory) (cap : Nat) :
    runOp policy (backing cap #[] none) mem (.take 0 1) = .ok ⟨false, backing cap #[] none, mem⟩ := by
  rw [take_step]
  rfl

/-- The decision holds the original prior, capacity and transferred tail. -/
theorem takes_original (policy : RunPolicy) (mem : Memory) (cap : Nat) (prior : Array Value) (tail : Value) :
    runOp policy (backing cap (prior.push tail) none) mem (.take 0 1) =
      .ok ⟨true, backing cap prior (some tail), mem⟩ := by
  rw [take_step]
  simp only [Array.back?_push, Array.pop_push]
  rfl

/-- A valid original vector leaves space to restore any replacement on the same budget. -/
theorem refill_succeeds (policy : RunPolicy) (mem : Memory) (cap : Nat) (prior : Array Value)
    (original replacement : Value) (valid : (prior.push original).size ≤ cap) :
    runOp policy (backing cap prior (some replacement)) mem (.put 0 1) =
      .ok ⟨true, backing cap (prior.push replacement) none, mem⟩ := by
  rw [put_step]
  simp only [Array.size_push] at valid
  have room : ¬cap ≤ prior.size := by omega
  simp [room]

#print axioms empty_refuses
#print axioms takes_original
#print axioms refill_succeeds
end Vive.Std.VectorPopIf
