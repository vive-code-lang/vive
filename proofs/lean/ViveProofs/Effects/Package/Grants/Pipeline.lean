-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Checked

/-! S-EFFECT-001 on every public shared key in the package
    compiler's checked function array. Its logical contract
    agrees with the physical row and its transitive authority. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem advertised (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (body : t.checked.pipeline = some p) : Advertised i.scope p.checked := by
  obtain ⟨_,active,_⟩ := run.pipeline body
  exact (grounded (units cap run) cap.exported.1 active.forwards).advertised active.admits

def Accurate (s : Scope) (p : CheckedModule) := ∀ m, Known s m → ∀ (n : String) hdr, m.members[n]? = some hdr → hdr.public →
  ∀ row ∈ p.functions, row.decl.name.text = key m n →
    row.effects = Effects.grants (some hdr.effects) ∧ (NeedsSpawn p (key m n) ↔ Permits hdr.effects)

theorem accurate (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (body : t.checked.pipeline = some p) : Accurate i.scope p.checked := by
  intro m known n hdr slot visible row mem id_
  obtain ⟨_,active,_⟩ := run.pipeline body
  have h := advertised cap run body _ mem _ (id_.symm ▸ Promise.here known slot visible)
  refine ⟨h,?_⟩
  rw [←id_,←active.admits.source.authority _ mem,h]
  by_cases spawn : "spawn" ∈ mask (some hdr.effects) <;> simp only [Effects.grants,spawn,↓reduceIte]
  all_goals simp only [mask,Option.getD_some,Array.mem_map] at spawn; simp [Permits,spawn]

theorem input_grants (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider retain deps = .ok out) :
    ∃ t, Preparation.Run i provider retain deps t out ∧ ∀ p, t.checked.pipeline = some p → Accurate i.scope p.checked := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨t,run,fun _ => accurate cap run⟩

end ViveProofs.Effects.Package.Grants
