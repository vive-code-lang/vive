-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.Semantics

namespace ViveProofs.Compiler
open Vive.Core Arithmetic

private theorem limits (r : IntRep) : 0 ≤ r.upper ∧
    (if r.signed then r.lower = -r.upper - 1 else r.lower = 0) := by
  cases r with
  | mk signed width => cases signed <;> cases width <;> decide

/-- The quotient overflows the object representation exactly for the
    most negative signed integer divided by minus one. -/
theorem quotient_fits (r : IntRep) {a b : Int}
    (ha : InRange r a) (hb : InRange r b) (nz : b ≠ 0) :
    InRange r (a.tdiv b) ↔
      ¬(r.signed = true ∧ a = r.lower ∧ b = -1) := by
  unfold InRange at *
  have h := limits r
  have bound := Int.natAbs_tdiv_le_natAbs a b
  cases hs : r.signed with
  | false =>
    simp [hs] at h
    have p := Int.tdiv_nonneg (show 0 ≤ a by omega) (show 0 ≤ b by omega)
    simp
    omega
  | true =>
    simp [hs] at h
    simp only [true_and]
    by_cases minus : b = -1
    · subst b
      rw [Int.tdiv_neg, Int.tdiv_one]
      omega
    by_cases plus : b = 1
    · subst b
      rw [Int.tdiv_one]
      omega
    by_cases zero : a = 0
    · subst a
      rw [Int.zero_tdiv]
      omega
    have strict : (a.tdiv b).natAbs < a.natAbs := by
      rw [Int.natAbs_tdiv]
      exact Nat.div_lt_self (by omega) (by omega)
    omega

/-- The truncating remainder of two represented integers always fits
    when the divisor is nonzero, including the extreme quotient case. -/
theorem remainder_fits (r : IntRep) {a b : Int}
    (ha : InRange r a) (hb : InRange r b) (nz : b ≠ 0) : InRange r (a.tmod b) := by
  have bound : (a.tmod b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  unfold InRange at *
  have h := limits r
  cases hs : r.signed with
  | true =>
    simp [hs] at h
    omega
  | false =>
    simp [hs] at h
    have p := Int.tmod_nonneg b (show 0 ≤ a by omega)
    omega

private theorem quotient_guard (r : IntRep) (a b : Int) :
    rejects (.divisor (if r.signed then some r.lower else none)) a b ↔
      b = 0 ∨ (r.signed = true ∧ a = r.lower ∧ b = -1) := by
  cases r.signed <;> simp [rejects] <;> omega

/-- The native quotient plan excludes every undefined division before
    computing the quotient. Refinements still decide its ordinary exit. -/
theorem quotient_correct (d : IntDomain) (a b : Int) (hd : Representable d)
    (ha : InRange d.rep a) (hb : InRange d.rep b) :
    run ⟨d.rep, d, .divisor (if d.rep.signed then some d.rep.lower else none), .quotient⟩ a b =
      outcome (if b = 0 then none else checked d (a.tdiv b)) := by
  simp only [run, quotient_guard]
  by_cases nz : b = 0
  · simp [nz, outcome]
  simp only [nz, false_or, ↓reduceIte]
  by_cases bad : d.rep.signed = true ∧ a = d.rep.lower ∧ b = -1
  · have miss := outside hd (fun fit => (quotient_fits _ ha hb nz).mp fit bad)
    rw [miss, if_pos bad]
    rfl
  have fit := (quotient_fits _ ha hb nz).mpr bad
  simp [bad, compute, nz, fit.1, fit.2, represent_id _ _ fit, finish_value fit]

/-- Remainder can return zero even when the corresponding division overflows.
    The signed minus-one arm bypasses the C remainder operator entirely. -/
theorem remainder_correct (d : IntDomain) (a b : Int)
    (ha : InRange d.rep a) (hb : InRange d.rep b) :
    run ⟨d.rep, d, .divisor none, .remainder d.rep.signed⟩ a b =
      outcome (if b = 0 then none else checked d (a.tmod b)) := by
  by_cases nz : b = 0
  · simp [run, rejects, nz, outcome]
  have fit := remainder_fits _ ha hb nz
  by_cases bypass : d.rep.signed = true ∧ b = -1
  · have zero : a.tmod b = 0 := by rw [bypass.2, Int.tmod_neg, Int.tmod_one]
    simp [run, rejects, compute, nz, bypass.1, bypass.2]
    rw [zero] at fit
    exact finish_value fit
  have div := (quotient_fits _ ha hb nz).mpr (fun h => bypass ⟨h.1, h.2.2⟩)
  simp [run, rejects, compute, nz, bypass, div.1, div.2, represent_id _ _ fit, finish_value fit]

end ViveProofs.Compiler
