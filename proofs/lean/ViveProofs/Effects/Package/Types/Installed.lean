-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Snapshot
import ViveProofs.Effects.Package.Headers

/-! The compiler reads a typed signature at every member and every
    successful alias in the original registry, including intermediate
    forwards. Closing the registry preserves the type interpretation. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package

theorem Unchanged.symm (h : Unchanged m n) : Unchanged n m := by
  unfold Unchanged at h ⊢
  rw [h]

theorem Unchanged.key (h : Unchanged m next) : Package.key next n = Package.key m n := by
  unfold Unchanged at h
  rw [h]

theorem Replaced.symm (h : Replaced a b) : Replaced b a := by
  cases h with
  | missing => exact .missing
  | module_ meta => exact .module_ meta.symm

theorem Snapshot.symm (h : Snapshot s t) : Snapshot t s := ⟨h.after,h.before,h.names.symm,fun k => (h.modules k).symm⟩

def Installed (s : Scope) (env : TypeEnv) := ∀ m, Known s m → ∀ n f, Resolves s m n f →
  ∃ ty, resolvedSignature s m f = .ok ty ∧ env.signatures[key m n]? = some ty

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {trace : Manifest.Trace M}

theorem achieved (cap : Manifest.Captured o pkg ordinary specs docs trace i) (known : Known trace.scope m)
    (target : Resolves trace.scope m n f) : ∃ next, Known i.scope next ∧ Unchanged m next ∧ next.members[n]? = some f := by
  by_cases own : m ∈ trace.registry.modules
  · obtain ⟨next,_,seen,closed⟩ := cap.batch.stored cap.source_scope.2 own
    exact ⟨next,seen,closed.header,(closed.member _ _).mpr target⟩
  have disjoint (src : Interface) (hit : src ∈ trace.registry.modules) : src.origin ≠ m.origin := by
    intro eq
    have present := cap.source_scope.2 _ hit
    rw [Known,eq,known] at present
    exact own (Option.some.inj present ▸ hit)
  refine ⟨m,by rw [Known,cap.batch.external disjoint]; exact known,rfl,?_⟩
  rcases cap.known known with ⟨b,hit,rfl⟩|⟨j,_,load⟩
  · exact (own (cap.incoming hit)).elim
  cases target with
  | member hit => exact hit
  | alias _ request _ _ _ => simp [(Headers.decoded load).2] at request

theorem installed (cap : Manifest.Captured o pkg ordinary specs docs trace i) (init : ImportedTypes.load i.scope = .ok out) :
    Installed trace.scope out.env := by
  intro m known n f target
  obtain ⟨next,seen,meta,slot⟩ := achieved cap known target
  have swap := (snapshot cap.batch cap.source_scope.1 cap.source_scope.2).symm
  obtain ⟨ty,t,read⟩ := Headers.captured cap init seen slot
  exact ⟨ty,swap.signature meta.symm t,meta.key ▸ read⟩

end ViveProofs.Effects.Package.Types
