-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Replacement.Selection
import ViveProofs.Inference.Discovery.Reduction

/-! The operation performed at the end of each production scan has
    exactly the original answers plus the forced value consequences
    of its pending replacements. A borrowed or owning aggregate
    cannot anchor such an equality. -/

namespace ViveProofs.Inference.Discovery.Replacement

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal

private def keep (env : TypeEnv) (f : Forest) (xs : List Edge) :=
  xs.filter (valuePair env (replacementTypes f xs))

private theorem valuePair_iff (env : TypeEnv) (trial : Forest) (e : Edge) :
    valuePair env trial e = true ↔ enabled env trial e := by
  unfold valuePair enabled
  cases observedType trial e.1 <;> simp

private theorem retained (env : TypeEnv) (h : Bounded f.nodes) (allocated : Scoped f.nodes.size xs)
    (compatible : ∃ σ, joint f xs σ) :
    Correct f (active env f xs) (.ok (replacementTypes f (keep env f xs))) := by
  have every (σ) : equations (keep env f xs) σ ↔ active env f xs σ := by
    have mem (e) : e ∈ keep env f xs ↔ e ∈ xs ∧ grounded env f xs e.1 := by
      rw [keep, List.mem_filter, valuePair_iff]
      exact and_congr_right (fun hit => enabled_iff xs h allocated compatible hit)
    simp only [equations, mem, and_imp, active]
  have model : ∃ σ, joint f (keep env f xs) σ := by
    obtain ⟨σ, full⟩ := compatible
    exact ⟨σ, full.1, (every σ).mpr full.selected.2⟩
  have correct := trial_exact (keep env f xs) h (fun p mem => allocated p (List.mem_filter.mp mem).1) model
  exact ⟨correct.1, correct.2.1, fun σ => (correct.2.2 σ).trans (and_congr_right fun _ => every σ)⟩

private def commit (enabled : Edge → Bool) (e : Edge) : Discover old Unit := do
  if enabled e then learn e.1 e.2

private theorem commit_eq (enabled : Edge → Bool) (xs : List Edge) (q : Snapshot old) :
    (sequence (commit enabled) xs q).2.forest = replacementTypes q.forest (xs.filter enabled) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [sequence, state_bind, ih]
    cases active : enabled x <;> simp only [commit, List.filter_cons, active, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def enact (enabled : Edge → Bool) (xs : List Edge) : Discover old Unit := do
  for e in xs do if enabled e then learn e.1 e.2

private theorem enact_eq (enabled : Edge → Bool) (xs : List Edge) :
    enact (old := old) enabled xs = sequence (commit enabled) xs := by
  rw [← list_sequence]
  unfold enact
  have tail (p : Discover old Unit) : (p >>= fun _ => pure ()) = p := bind_pure p
  rw [tail]
  congr 1
  funext e _
  unfold commit
  cases enabled e <;> rfl

private theorem settle_eq (xs : List Edge) (q : Snapshot old) :
    (settleReplacements xs q).2.forest =
      if xs.any (touches q.types q.forest) then replacementTypes q.forest (keep q.types q.forest xs) else q.forest := by
  let ok := valuePair q.types (replacementTypes q.forest xs)
  change ((if xs.any (touches q.types q.forest) then enact ok xs else pure ()) q).2.forest = _
  split
  · rw [enact_eq, commit_eq]
    rfl
  · rfl

theorem settle_exact (q : Snapshot old) (xs : List Edge) (h : Bounded q.forest.nodes)
    (scope : Scoped q.forest.nodes.size xs) (compatible : ∃ σ, joint q.forest xs σ) :
    Correct q.forest (active q.types q.forest xs) (.ok (settleReplacements xs q).2.forest) := by
  rw [settle_eq]
  split
  · exact retained q.types h scope compatible
  · rename_i disabled
    have none : xs.any (touches q.types q.forest) = false := by simpa only [Bool.not_eq_true] using disabled
    exact ⟨rfl, h, fun _ => ⟨fun init => ⟨init, fun e mem yes => (unanchored compatible none e mem yes).elim⟩,
      And.left⟩⟩

/-- Every new answer is a value forced by the joint equalities.
    The implication also holds in reverse, including for chains of
    assignments anchored by a later use. -/
theorem settle_iff (q : Snapshot old) (xs : List Edge) (h : Bounded q.forest.nodes)
    (scope : Scoped q.forest.nodes.size xs) (compatible : ∃ σ, joint q.forest xs σ)
    (i : Var) (t : Ty) :
    observedType (settleReplacements xs q).2.forest i = some t ↔
      observedType q.forest i = some t ∨ (valueAnchor q.types t = true ∧ forced q.forest xs i t) := by
  rw [observed_iff, ← selected_iff compatible]
  simp only [(settle_exact q xs h scope compatible).2.2, selected]

end ViveProofs.Inference.Discovery.Replacement
