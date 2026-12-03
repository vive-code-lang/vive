-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Resolution

/-! The pattern and operand passes replace each source instruction
    with a nonempty span. Labels address the start of those spans. -/
namespace ViveProofs.ControlFlow

open Vive.Core

structure Starts (indices : Array Nat) (inputs emitted : Nat) : Prop where
  size : indices.size = inputs
  count : inputs ≤ emitted
  positions : ∀ i ∈ indices, i < emitted

theorem Starts.empty (n) : Starts #[] 0 n := ⟨rfl,by omega,by simp⟩

theorem Starts.push (s : Starts indices inputs emitted) (grow : emitted < more) :
    Starts (indices.push emitted) (inputs+1) more := by
  refine ⟨by simp [s.size],by have := s.count; omega,?_⟩
  intro i h
  rcases Array.mem_push.mp h with prior | rfl
  · exact Nat.lt_trans (s.positions _ prior) grow
  · exact grow

theorem Starts.get (s : Starts indices inputs emitted) (bound : i < inputs) : indices[i]! < emitted := by
  have h : i < indices.size := s.size.symm ▸ bound
  rw [getElem!_pos indices i h]
  exact s.positions _ (Array.getElem_mem h)

theorem explained {action : Result α} (ok : problemAt site action = .ok x) : action = .ok x := by
  cases action <;> first | contradiction | exact ok

def Yields (post : α → Prop) : ForInStep α → Prop
  | .done _ => False
  | .yield x => post x

/-- Each successful iteration appends a span and advances the input
    position. The error case may interrupt construction. -/
theorem progress {xs : List α} {step : α → β → Result (ForInStep β)} (P : Nat → β → Prop)
    (start : P i val) (ok : forIn xs val step = .ok out)
    (each : ∀ j x v, P j v → Result.Ensures (Yields (P (j+1))) (step x v)) :
    P (i+xs.length) out := by
  induction xs generalizing val i with
  | nil => rw [List.forIn_nil] at ok; cases Except.ok.inj ok; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨head,hit,tail⟩ := Result.bind_ok ok
    have next := each i x val start
    unfold Result.Ensures at next
    have got := next head hit
    cases head with
    | done => contradiction
    | yield y =>
      rw [List.length_cons,show i + (xs.length + 1) = (i+1) + xs.length by omega]
      exact ih got tail

end ViveProofs.ControlFlow
