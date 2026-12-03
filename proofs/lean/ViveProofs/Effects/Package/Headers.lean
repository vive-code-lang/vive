-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Headers.Table
import ViveProofs.Effects.Package.Headers.Order
import ViveProofs.Effects.Package.Preparation.Stages

/-! Every member in the registry after successful input acquisition
    has its resolved signature in the initial checking environment. -/
namespace ViveProofs.Effects.Package.Headers
open Vive.Surface Vive.Surface.Package
open Std (HashMap)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem captured (c : Manifest.Captured o pkg ordinary specs docs trace i)
    (pass : ImportedTypes.load i.scope = .ok out) (owner : Known i.scope m) (decl : m.members[n]? = some f) :
    ∃ ty, resolvedSignature i.scope m f = .ok ty ∧ out.env.signatures[memberName m.package m.name n]? = some ty :=
  loaded pass c.exported.1 owner ((acquired c owner n).mpr (by
    simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,decl])) decl

theorem captured_iff (c : Manifest.Captured o pkg ordinary specs docs trace i)
    (pass : ImportedTypes.load i.scope = .ok out) (owner : Known i.scope m) (decl : m.members[n]? = some f) :
    out.env.signatures[memberName m.package m.name n]? = some sig ↔ Header i.scope m f sig := by
  obtain ⟨_,read,hit⟩ := captured c pass owner decl
  rw [hit,←resolved_iff,read]
  simp

def Installed (s : Scope) (env : TypeEnv) :=
  ∀ m, Known s m → ∀ (n : String) f, m.members[n]? = some f →
    ∃ ty, Header s m f ty ∧ env.signatures[memberName m.package m.name n]? = some ty

theorem installed (c : Manifest.Captured o pkg ordinary specs docs trace i) (pass : ImportedTypes.load i.scope = .ok out) :
    Installed i.scope out.env := by
  intro _ owner _ _ decl
  obtain ⟨ty,read,hit⟩ := captured c pass owner decl
  exact ⟨ty,resolved_iff.mp read,hit⟩

theorem input_headers (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) inputs)
    (prepare_ : prepare inputs provider keep deps = .ok out) :
    ∃ t, Preparation.Run inputs provider keep deps t out ∧ Installed inputs.scope t.imported.env := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages prepare_
  exact ⟨t,run,installed cap run.imported⟩

end ViveProofs.Effects.Package.Headers
