-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.Guards
import Vive.Memory.Check

/-! Host wrappers check every pair of outputs, every argument against every
    output, and every pair of arguments containing at least one writer. -/
namespace Vive.Core.ByteRanges
open Vive.Memory

def guardChecks (valid : ρ → Bool) (overlap : ρ → ρ → Bool)
    (view : α → ρ) (mode : α → Mode) (result : β → ρ) (args : List α) (outs : List β) : Prop :=
  (∀ row ∈ guardRows (fun _ => true) outs,
    valid (result row.1) ∧ ∀ b ∈ row.2, overlap (result row.1) (result b) = false) ∧
  (∀ row ∈ guardRows (fun a => mode a == .write) args,
    (valid (view row.1) ∧ ∀ out ∈ outs, overlap (view row.1) (result out) = false) ∧
    ∀ b ∈ row.2, overlap (view row.1) (view b) = false)

/-- Disjointness is required for exactly the argument pairs selected by the guard rows. -/
theorem writer_pair_iff (a b : Span) (ma mb : Mode) :
    ((ma == .write || mb == .write) → a.disjoint b) ↔
      (Loan.mk a ma).compatible ⟨b, mb⟩ := by
  cases ma <;> cases mb <;> simp [Loan.compatible]

/-- Every selected descriptor is validated. The intersection check need only
    agree with span disjointness on valid pairs, even if a pair is visited first. -/
theorem guardChecks_iff {valid : ρ → Bool} {overlap : ρ → ρ → Bool} (span : ρ → Span)
    (apart : ∀ a b, valid a → valid b → (overlap a b = false ↔ (span a).disjoint (span b)))
    (view : α → ρ) (mode : α → Mode) (result : β → ρ) (args : List α) (outs : List β) :
    guardChecks valid overlap view mode result args outs ↔
    (∀ o ∈ outs, valid (result o)) ∧ (∀ a ∈ args, valid (view a)) ∧
      (outs.map (fun o => Loan.mk (span (result o)) .write) ++
        args.map (fun a => Loan.mk (span (view a)) (mode a))).Pairwise Loan.compatible := by
  unfold guardChecks
  rw [guardRows_iff (fun _ => true) (fun o => valid (result o))
        (fun a b => overlap (result a) (result b) = false) outs,
      guardRows_iff (fun a => mode a == .write)
        (fun a => valid (view a) ∧ ∀ o ∈ outs, overlap (view a) (result o) = false)
        (fun a b => overlap (view a) (view b) = false) args]
  have inputs (a b : α) (ha : valid (view a)) (hb : valid (view b)) :
      ((mode a == .write || mode b == .write) → overlap (view a) (view b) = false) ↔
        (Loan.mk (span (view a)) (mode a)).compatible ⟨span (view b), mode b⟩ := by
    rw [apart _ _ ha hb, writer_pair_iff]
  have outputs (a b : β) (ha : valid (result a)) (hb : valid (result b)) :
      overlap (result a) (result b) = false ↔
        (Loan.mk (span (result a)) .write).compatible ⟨span (result b), .write⟩ := by
    simp [apart _ _ ha hb, Loan.compatible]
  have cross (a : α) (o : β) (ha : valid (view a)) (ho : valid (result o)) :
      overlap (view a) (result o) = false ↔
        (Loan.mk (span (result o)) .write).compatible ⟨span (view a), mode a⟩ := by
    rw [apart _ _ ha ho]
    simp [Loan.compatible, Span.disjoint, or_comm, or_left_comm, or_assoc, eq_comm]
  simp only [Bool.true_or, true_implies, forall_and, List.pairwise_append, List.pairwise_map, List.forall_mem_map]
  constructor
  · rintro ⟨⟨out, outPairs⟩, ⟨⟨arg, argOut⟩, argPairs⟩⟩
    exact ⟨out, arg, outPairs.imp_of_mem (fun i j => (outputs _ _ (out _ i) (out _ j)).mp),
      argPairs.imp_of_mem (fun i j => (inputs _ _ (arg _ i) (arg _ j)).mp),
      fun o ho a ha => (cross a o (arg a ha) (out o ho)).mp (argOut a ha o ho)⟩
  · rintro ⟨out, arg, outPairs, argPairs, outArg⟩
    exact ⟨⟨out, outPairs.imp_of_mem (fun i j => (outputs _ _ (out _ i) (out _ j)).mpr)⟩,
      ⟨⟨arg, fun a ha o ho => (cross a o (arg a ha) (out o ho)).mpr (outArg o ho a ha)⟩,
        argPairs.imp_of_mem (fun i j => (inputs _ _ (arg _ i) (arg _ j)).mpr)⟩⟩

end Vive.Core.ByteRanges
