-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Agenda

/-! A reported type is exactly the value shared by all assignments
    in the largest closed set. An unreported slot can take every
    type in that set. The result depends on the clauses themselves
    and their annotations, independently of worklist order. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Watching (typeAt type_iff)

theorem Resolution.principal (h : Resolution n models f) (slot : i < n) (ty : Ty) :
    typeAt f i = some ty ↔ Forced models i ty :=
  ⟨h.complete.forced slot,fun all => (type_iff ..).mpr (all.restrict h.sound)⟩

theorem Resolution.free (h : Resolution n models f) (unknown : typeAt f i = none) (ty : Ty) :
    ∃ σ, models σ ∧ σ i = ty :=
  ⟨f.resolve (fun _ => ty),h.sound _ (resolve_fits ..),by
    unfold typeAt Watching.root at unknown
    simp [Forest.resolve,unknown]⟩

theorem Resolution.agree (h : Resolution n models f) (k : Resolution n others g) (eq : models = others)
    (slot : i < n) : typeAt f i = typeAt g i := by
  have both (ty) : typeAt f i = some ty ↔ typeAt g i = some ty := by
    rw [h.principal slot,k.principal slot,eq]
  cases a : typeAt f i with
  | some ty => exact ((both ty).mp a).symm
  | none =>
    cases b : typeAt g i with
    | none => rfl
    | some ty => cases a.symm.trans ((both ty).mpr b)

theorem principal (spec : Scans (language (context q)) q.store.size ds rules) (bound : Bounded q.store.forest.nodes)
    (compatible : ExistsModel (ModelSet q ds rules)) (slot : i < q.store.size) (ty : Ty) :
    typeAt (discover q ds) i = some ty ↔ Forced (ModelSet q ds rules) i ty :=
  (discover_exact spec bound compatible).principal slot ty

theorem order (x : Scans (language (context q)) q.store.size ds rules)
    (y : Scans (language (context q)) q.store.size es rules) (bound : Bounded q.store.forest.nodes)
    (compatible : ExistsModel (ModelSet q ds rules)) (members : ∀ d, d ∈ ds ↔ d ∈ es) (slot : i < q.store.size) :
    typeAt (discover q ds) i = typeAt (discover q es) i := by
  have eq : ModelSet q ds rules = ModelSet q es rules := same members
  exact (discover_exact x bound compatible).agree (discover_exact y bound (eq ▸ compatible)) eq slot

end ViveProofs.Inference.Discovery.Conditional
