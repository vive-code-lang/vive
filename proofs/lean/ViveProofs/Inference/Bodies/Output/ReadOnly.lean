-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Parameters

/-! With no conversion hints the tests are read-only in the
    model of the store. Finalizing rows can compress paths,
    preserving all choices for potentially unresolved slots. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Effects.Generation (Relates Sequence)
open scoped ViveProofs.Effects.Generation
open ViveProofs.Parser (Reads)

structure ReadOnly (q z : Problem) : Prop where
  models : Model z.store = Model q.store
  signatures : z.signatures = q.signatures
  requests : z.templateCalls = q.templateCalls

theorem ReadOnly.fixed (store : z.store = q.store) (signatures : z.signatures = q.signatures)
    (req : z.templateCalls = q.templateCalls) : ReadOnly q z := ⟨congrArg Model store,signatures,req⟩

theorem ReadOnly.then (h : ReadOnly q z) (k : ReadOnly z u) : ReadOnly q u :=
  ⟨k.models.trans h.models,k.signatures.trans h.signatures,k.requests.trans h.requests⟩

instance : Std.Refl ReadOnly := ⟨fun _ => .fixed rfl rfl rfl⟩
instance : Trans ReadOnly ReadOnly ReadOnly := ⟨ReadOnly.then⟩

private theorem compressed (s : Store) (i : Var) : Model (s.typeOf i).2 = Model s :=
  funext fun σ => propext ((s.forest.find i).preserves.models σ)

theorem ReadOnly.answers (h : ReadOnly q z) (i : Var) : (z.store.typeOf i).1 = (q.store.typeOf i).1 := by
  apply Option.ext
  intro ty
  change _ = some ty ↔ _ = some ty
  exact ⟨Persistence.Retains.known (fun _ sat => h.models.symm ▸ sat),Persistence.Retains.known (fun _ sat => h.models ▸ sat)⟩

abbrev ChecksOnly (m : Solve α) := Relates ReadOnly m

theorem known_step (site i msg) : ChecksOnly (Elaboration.known site i msg) := by
  constructor
  intro q x z ok
  obtain ⟨_,rfl⟩ := (Persistence.known_reads ..).mp ok
  exact ⟨compressed q.store i,rfl,rfl⟩

theorem constraint (p c) : ChecksOnly (checkConstraint p c) := by
  constructor
  intro q x z h
  unfold Reads checkConstraint at h
  dsimp only at h
  have read := compressed q.store c.subject.2
  repeat' first
    | (cases h <;> exact ⟨read,rfl,rfl⟩)
    | split at h

theorem checks_only (q : Problem) : ChecksOnly (checkUses q.constraints) := by
  apply Relates.array_fold
  rintro _ ⟨_,_⟩
  exact constraint ..

theorem closed_requests (ok : solveConstraints q = .ok () z) : z.templateCalls = q.templateCalls := by
  unfold solveConstraints at ok
  cases hint : Defaults.solve q.store q.defaults <;> rw [hint] at ok
  · cases ok
  · exact ((checks_only q).success ok).requests

theorem closed (ok : solveConstraints q = .ok () z) (hints : q.defaults = #[]) : ReadOnly q z := by
  have no : Defaults.solve q.store q.defaults = .ok q.store := by rw [hints]; rfl
  rw [solveConstraints,no] at ok
  exact (checks_only q).success ok

local macro "reads_only" : tactic => `(tactic| repeat' first
  | exact ReadOnly.fixed rfl rfl rfl
  | with_reducible exact known_step ..
  | with_reducible exact Relates.pure _
  | with_reducible exact Relates.get
  | with_reducible exact Relates.lift _
  | flow_step Relates.bind)

private theorem list_fold (xs : List α) (act : β → α → Solve β) (h : ∀ b a, ChecksOnly (act b a)) (b : β) :
    ChecksOnly (xs.foldlM act b) := by simpa using Relates.array_fold xs.toArray act h b

private theorem map (row : Inferred) (sites : SiteMap α) (slot : α → Var)
    (build : α → Ty → β) : ChecksOnly (row.resolveMap sites slot build) := by
  unfold Inferred.resolveMap
  rw [Std.HashMap.foldM_eq_foldlM_toList]
  apply list_fold
  reads_only

theorem finalize (row : Inferred) : ChecksOnly (Elaboration.finish row) := by
  have sites : ChecksOnly row.resolveSites := map ..
  have bindings : ChecksOnly row.resolveBindings := map ..
  unfold Elaboration.finish resolveParameter
  reads_only

theorem emit (plan : Instances) (ts row) : ChecksOnly (plan.emit ts row) := by
  unfold Instances.emit
  exact Relates.bind (finalize _) fun _ => Relates.pure _

theorem emitting (plan : Instances) (ts) : ChecksOnly (plan.rows.mapM (plan.emit ts)) :=
  Relates.array_mapM _ _ fun r _ => emit _ _ r

end ViveProofs.Inference.Bodies.Output
