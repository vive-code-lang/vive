-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Exact
import ViveProofs.Effects.Package.Grants.Emitted

/-! Public grant arrays in a chain of package compilations built
    from source agree in the header, the checked implementation
    and the compiler's returned signature. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def Exact (scope : Scope) (env : TypeEnv) :=
  ∀ m, Known scope m → ∀ (n : String) f, m.members[n]? = some f → f.public →
    ∃ sig, env.signatures[key m n]? = some sig ∧ sig.effects = f.effects.map Token.text ∧ Mask sig.effects

theorem masks (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (incoming : Imports docs) : Exact i.scope t.checked.env := by
  intro m known n f slot pub
  have legal := valid cap incoming known _ _ slot pub
  obtain ⟨sig,hit,eq⟩ := storage cap run known slot pub legal
  exact ⟨sig,hit,eq,eq.symm ▸ legal⟩

theorem input_masks (supplied : FromSource docs) (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider retain deps = .ok out) : ∃ t, Preparation.Run i provider retain deps t out ∧ Exact i.scope t.checked.env := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨t,run,masks cap run supplied.imports⟩

theorem index_masks (supplied : FromSource docs) (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider true deps = .ok out) : ∃ idx, out.index? = some idx ∧ Exact i.scope idx.types := by
  obtain ⟨t,run,all_⟩ := input_masks supplied read ok
  obtain ⟨idx,some_,_,env,_⟩ := retained run
  exact ⟨idx,some_,env.symm ▸ all_⟩

end ViveProofs.Effects.Package.Grants
