-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Headers
import ViveProofs.Effects.Package.Transport.Finalizers
import ViveProofs.Effects.Package.Emission
import ViveProofs.Effects.Package.Types.Vocabulary

/-! The compiler transports only accepted public grants when its
    dependencies do. In a chain of source builds that property
    follows by induction from the outermost provider documents. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Manifest (Captured)
open ViveProofs.Json (field?)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {n : String}

theorem Valid.view (h : Valid m) (scope env) : Valid (Emission.view scope env m) := by
  intro k f hit pub
  rw [Emission.lookup] at hit
  split at hit
  · obtain ⟨origin,slot,rfl⟩ := Option.map_eq_some.mp hit
    rw [Emission.advertised_eq] at pub ⊢
    exact h k origin slot pub
  · exact h k f hit pub

theorem Valid.received (h : Valid m) (load : Interface.fromApi m.api = .ok out) : Valid out := by
  intro k hdr slot visible
  obtain ⟨n,f,seen,pub,eq⟩ := Transport.public_source load slot visible
  change Mask (Transport.effects hdr)
  rw [eq.effects]
  exact h n f seen pub

theorem reloaded (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (incoming : Imports docs) (mem : m ∈ i.modules) (send : field? out.logical m.origin = some j)
    (load : Interface.fromApi j = .ok copy) : Valid copy := by
  rw [run.logical,Preparation.Stages.published,Emission.sent mem (Emission.owned cap.exported.2.1.loaded mem)] at send
  cases Option.some.inj send
  have h := valid cap incoming (cap.exported.2.1.loaded _ mem)
  exact (h.view i.scope t.checked.env).received load

inductive Issued (docs : List Lean.Json) : Lean.Json → Prop where
  | build (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
      (ok : prepare i provider retain deps = .ok out) (here : m ∈ i.modules)
      (send : field? out.logical m.origin = some doc) : Issued docs doc

inductive Produced : Lean.Json → Prop where
  | build (step : Issued docs doc) (prior : ∀ j ∈ docs, Produced j) : Produced doc

theorem Produced.valid (issued : Produced j) : ∀ m, Interface.fromApi j = .ok m → Valid m := by
  induction issued with
  | build step _ prior =>
    cases step with | build read ok mem send =>
    obtain ⟨_,_,cap⟩ := Manifest.input_files read
    obtain ⟨_,run⟩ := Preparation.stages ok
    exact fun _ load => reloaded cap run prior mem send load

theorem Produced.header (issued : Produced j) : Types.SourceHeader j := by
  cases issued with
  | build step _ =>
    cases step with | build read ok mem send => exact .issued read ok mem send

def FromSource (docs : List Lean.Json) := ∀ j ∈ docs, Produced j

theorem FromSource.empty : FromSource [] := by simp [FromSource]

theorem FromSource.imports (h : FromSource docs) : Imports docs := fun j hit => (h j hit).valid

theorem FromSource.types (h : FromSource docs) : Types.FromSources docs := Types.from_sources (fun j hit => (h j hit).header)

end ViveProofs.Effects.Package.Grants
