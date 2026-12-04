-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Registry
import ViveProofs.Effects.Package.Grants.Forms

/-! For an empty or singleton advertised grant the logical header
    and final signature contain precisely the same effect names. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {n : String}

theorem storage (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope m) (slot : m.members[n]? = some f) (pub : f.public) (shape : Legal f.effects) :
    ∃ sig, t.checked.env.signatures[key m n]? = some sig ∧ sig.effects = f.effects.map Token.text := by
  rcases alternatives run (key m n) with retained|⟨p,pipe,row,mem,name⟩
  · obtain ⟨sig,hdr,hit⟩ := Headers.installed cap run.imported m known n f slot
    exact ⟨sig,retained.trans hit,hdr.effects⟩
  obtain ⟨us,stage,env⟩ := run.pipeline pipe
  have forms := forwarded (units cap run).agreed cap.exported.1 stage.forwards
  have source_ := checked_form stage.admits forms (Promise.here known slot pub) shape
  obtain ⟨sig,held,legal_⟩ := Environment.active stage.admits mem name source_
  rw [←env] at held
  have granted : "spawn" ∈ sig.effects ↔ "spawn" ∈ f.effects.map Token.text := by
    rw [permission cap run known slot pub held]
    simp [Permits]
  refine ⟨sig,held,?_⟩
  change Mask (f.effects.map Token.text) at shape
  rcases legal_ with a|a <;> rcases shape with b|b <;> simp [a,b] at granted ⊢

end ViveProofs.Effects.Package.Grants
