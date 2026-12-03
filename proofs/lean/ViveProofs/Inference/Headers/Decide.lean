-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Formals
import ViveProofs.Inference.Headers.Principal

/-! Production preparation succeeds exactly when each resolved source
    header satisfies the mode and result policies. Combining this
    decision with a compatible derivation gives an inference theorem
    stated entirely in terms of the resolved declarations. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads)
open Traversal (sequence)

def LegalHeaders (work : Array Work) (env : TypeEnv) (ext : Std.HashSet String) :=
  ∀ w ∈ work, Legal env ext w

private theorem work_iff (catalog : Catalog q) (xs : List Work) :
    Can (sequence registerWork xs) q ↔ ∀ w ∈ xs, Legal q.env q.externalNames w := by
  induction xs generalizing q with
  | nil => simp [sequence, can_pure]
  | cons x xs ih =>
    rw [sequence, can_then (target := ∀ w ∈ xs, Legal q.env q.externalNames w) _ _ _ ?_, registerWork_iff,
      List.forall_mem_cons]
    intro _ z read
    have next := registerWork_ok catalog read
    have ext : z.externalNames = q.externalNames := by
      have h := congrArg Problem.externalNames next.same
      exact h
    rw [ih next.catalog, next.env, ext]

private theorem supply_can (xs : List External) (q : Problem) : Can (sequence registerItem xs) q := by
  induction xs generalizing q with
  | nil => exact can_pure ..
  | cons x xs ih =>
    rw [sequence, can_final _ _ _ (fun _ z => ih z)]
    exact import_can ..

theorem register_iff (cat : Catalog q) (work : Array Work) :
    Can (registerSignatures work) q ↔ LegalHeaders work q.env q.externalNames := by
  rw [register_series, can_get, can_final _ _ _ (fun _ z => supply_can _ z), work_iff cat]
  simp [LegalHeaders]

private theorem finish_can (p : Solve α) (q : Problem) : Succeeds (Pass.finish p q) ↔ Can p q := by
  constructor
  · rintro ⟨⟨v, z⟩, h⟩
    exact ⟨v, z, ViveProofs.Parser.finish_iff.mp h⟩
  · rintro ⟨v, z, h⟩
    exact ⟨(v,z), ViveProofs.Parser.finish_iff.mpr h⟩

theorem prepare_iff (work : Array Work) (env : TypeEnv) (ext : Std.HashSet String) (ts : Templates) :
    Succeeds (prepare work env ext ts) ↔ LegalHeaders work env ext := by
  let q := start env ext ts
  have reg := register_iff (q := q) (blank empty_frame rfl) work
  change _ ↔ LegalHeaders work q.env q.externalNames
  rw [← reg, ← finish_can]
  change Succeeds (Pass.finish (registerSignatures work) q >>= fun p => pure (BodyChecker.mk p.2)) ↔ _
  cases Pass.finish (registerSignatures work) q <;> simp [Succeeds, Bind.bind, Except.bind, pure, Except.pure]

/-- Preparation followed by private type installation succeeds for
    exactly the legal headers, regardless of statement forms. -/
theorem setup_iff (work : Array Work) (env : TypeEnv) (ext : Std.HashSet String) (ts : Templates) :
    (∃ checker z, prepare work env ext ts = .ok checker ∧ privateInputs (declarations work) checker.problem = .ok () z) ↔
      LegalHeaders work env ext := by
  rw [←prepare_iff work env ext ts]
  constructor
  · rintro ⟨c,_,ok,_⟩
    exact ⟨c,ok⟩
  · rintro ⟨c,ok⟩
    obtain ⟨_,run,_⟩ := (prepared ok).catalog.frame.installs (declarations work)
    exact ⟨c,_,ok,run⟩

/-- A legal set of headers and one compatible source derivation suffice.
    The answer for each position is its declared type or its eligible
    uniquely determined type. This phase precedes body validation. -/
theorem infer_positions (headers : LegalHeaders work env ext)
    (source : Recognized (specification work env ts) (declarations work)) :
    ∃ checker z, prepare work env ext ts = .ok checker ∧ privateInputs (declarations work) checker.problem = .ok () z ∧
      Answers (specification work env ts) (declarations work) z := by
  obtain ⟨checker, ok⟩ := (prepare_iff work env ext ts).mpr headers
  obtain ⟨z, own, answers⟩ := prepared_inputs ok source
  exact ⟨checker, z, ok, own, answers⟩

/-- Permuting distinct source declarations can change the allocations
    and worklist schedule. It preserves every answer by source address. -/
theorem infer_order (headers : LegalHeaders work env ext) (unique : UniqueNames work)
    (same : ∀ w, w ∈ work ↔ w ∈ other) (model : Recognized (specification work env ts) (declarations work)) :
    ∃ a b z y, prepare work env ext ts = .ok a ∧ prepare other env ext ts = .ok b ∧
      privateInputs (declarations work) a.problem = .ok () z ∧ privateInputs (declarations other) b.problem = .ok () y ∧
      readPosition z = readPosition y := by
  obtain ⟨a, ok⟩ := (prepare_iff work env ext ts).mpr headers
  obtain ⟨b, also⟩ := (prepare_iff other env ext ts).mpr (by simpa only [LegalHeaders, same] using headers)
  obtain ⟨z, y, rest⟩ := prepared_order ok also unique same model
  exact ⟨a, b, z, y, ok, also, rest⟩

end ViveProofs.Inference.Headers
