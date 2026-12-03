-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Logical
import ViveProofs.Effects.Package.Claims.External

/-! The keys of every type table identify their stored declarations.
    Local entries come from the exact acquired source, including
    its visibility and nominal type definition. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Effects.Package
open Catalog (TypeKeys)

theorem decoded_keys (ok : Interface.fromApi doc = .ok m) : TypeKeys m := by
  obtain ⟨_,_,read⟩ := (tables ok).types
  intro n d found
  obtain ⟨j,decode⟩ := decoded read found
  obtain ⟨_,_,result⟩ := Vive.Core.Result.bind_ok decode
  cases result
  rfl

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem sources (cap : Manifest.Captured o pkg ordinary specs docs trace i) (mem : m ∈ i.modules) :
    ∃ b ∈ trace.bundles, b.spec.name = m.name ∧ ∀ (n : String) d,
      m.types[n]? = some d ↔ d.name.text = n ∧ Catalog.nominal d.value ∧
        ∃ body u, Manifest.From b body u ∧ d ∈ u.declarations := by
  obtain ⟨b,src,done_⟩ := cap.public_source mem
  have admitted := cap.catalog.admitted _ src
  refine ⟨b,src,?_,?_⟩
  · rw [done_.header]; exact admitted.address.2.symm
  rw [done_.header]
  exact admitted.type_iff

theorem acquired_keys (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (known : Known i.scope m) : TypeKeys m := by
  by_cases local_ : m.origin ∈ i.localModules
  · obtain ⟨u,mem,eq⟩ := (Workers.local_iff ..).mp local_
    have owner := cap.exported.2.1.loaded _ mem
    unfold Known at owner known
    rw [eq] at owner
    cases Option.some.inj (known.symm.trans owner)
    obtain ⟨_,_,_,read⟩ := sources cap mem
    exact fun n d hit => ((read n d).mp hit).1
  obtain ⟨_,_,ok⟩ := cap.dependency known local_
  exact decoded_keys ok

/-- The same property holds during the initial forwarding traversal. -/
theorem raw_keys (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (known : Known trace.scope m) : TypeKeys m := by
  rcases cap.known known with ⟨_,mem,rfl⟩|⟨_,_,doc⟩
  · exact (cap.catalog.admitted _ mem).keys
  · exact decoded_keys doc

end ViveProofs.Inference.Package.Nominal
