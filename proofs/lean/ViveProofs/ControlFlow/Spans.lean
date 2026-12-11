-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.Core.SourceScope

/-! Bounds on source labels and numeric edges. The pattern and
    operand passes replace each instruction with a nonempty span
    and relocate its labels to the start of that span. -/
namespace ViveProofs.ControlFlow

open Vive.Core

def Within (n : Nat) : Instr → Prop
  | .jump k => k < n
  | .step _ y z => y < n ∧ z < n
  | _ => True

theorem Within.le (h : Within n ins) (size : n ≤ m) : Within m ins := by
  cases ins <;> simp [Within] at * <;> omega

theorem Within.successors (h : Within n ins) : ∀ k ∈ ins.successors, k < n := by
  cases ins <;> simp_all [Within,Instr.successors,Instr.edges]

structure Graph (code : Array Instr) : Prop where
  entry : 0 < code.size
  edges : ∀ ins ∈ code, Within code.size ins

theorem Graph.get (h : Graph code) (pc : Nat) (hi : pc < code.size) : Within code.size code[pc]! := by
  rw [getElem!_pos code pc hi]
  exact h.edges _ (Array.getElem_mem hi)

structure Labelled (d : Proc) : Prop where
  entry : 0 < d.body.size
  labels : ∀ item ∈ d.labels, item.2 < d.body.size

/-- Each instruction has a source location, and every retained label
    names one of those positions. -/
structure Aligned (decl : Proc) (code : Array Instr) : Prop extends Graph code where
  width : decl.body.size = code.size
  labelled : Labelled decl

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
