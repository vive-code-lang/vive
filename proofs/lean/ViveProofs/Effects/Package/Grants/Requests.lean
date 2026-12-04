-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Nominal
import ViveProofs.Effects.Package.Claims.Retention

/-! A physical forwarding request at a registered module's symbol
    belongs to a local implementation file in that module. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem request_owner (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope m) (request : key m n ∈ Physical.names t.inputs) :
    m ∈ i.modules ∧ ∃ c d, Claims.Issued i t.imported.env deps c d ∧ c.owner = m ∧ c.decl.name.text = n ∧
      d.name.text = key m n ∧ ∃ k, Physical.Target c.decl k := by
  obtain ⟨p,d,k,at_,name,link⟩ := Claims.requested request
  have ⟨_,_,_,fn,_⟩ := link
  have src := authored (data cap) cap.exported.1 run.imported at_ fn
  obtain ⟨c,read,k',req⟩ := Claims.local_alias cap run src link
  have mem := (cap.lexical.owners _ read.1 _ read.2.1).1
  rcases read.symbol cap.lexical (Claims.target_defined req) with shared|priv
  · obtain ⟨rfl,rfl⟩ := same (cap.exported.2.1.loaded _ mem) known (shared.symm.trans name)
    exact ⟨mem,c,d,read,rfl,rfl,name,k',req⟩
  exact (unit_symbol_apart _ _ _ _ _ _ (priv.symm.trans name)).elim

theorem external_fresh (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope m) (external_ : m.origin ∉ i.localModules) : key m n ∉ Physical.names t.inputs := by
  intro ask
  exact external_ ((Inference.Package.Workers.local_iff ..).mpr ⟨m,(request_owner cap run known ask).1,rfl⟩)

end ViveProofs.Effects.Package.Grants
