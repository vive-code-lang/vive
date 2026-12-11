-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.Headers
import ViveProofs.Inference.Bodies.World
import ViveProofs.Inference.Persistence.Contract

/-! The contract check decides the declaration policy using
    previously forced positions. Successful reads compress
    paths and preserve the precise set of satisfying assignments. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (Reads)
open Effects.Generation (Relates)

def Stable (q z : Problem) := Ready q → Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ)

private instance : Std.Refl Stable := ⟨fun _ h => ⟨Change.quiet h rfl rfl rfl,fun _ x => x⟩⟩

private instance : Trans Stable Stable Stable := ⟨fun a b r => by
  obtain ⟨first,keep⟩ := a r
  obtain ⟨last,more⟩ := b first.ready
  exact ⟨first.then last,fun σ h => more σ (keep σ h)⟩⟩

private theorem read_known (site i msg) : Relates Stable (Elaboration.known site i msg) := by
  constructor
  intro q v z hit ready
  obtain ⟨_,rfl⟩ := (Persistence.known_reads ..).mp hit
  obtain ⟨_,_,run,step,preserve,_⟩ := typeOf_stable ready i
  cases run
  exact ⟨step,preserve⟩

theorem entry (w : Work) (f : Signature) (h : Persistence.Entry w f (Persistence.facts q) t) :
    ∃ z, Reads (w.checkContract f) q t z ∧ Stable q z := by
  obtain ⟨z,run⟩ := (Persistence.checkContract_iff ..).mpr h
  exact ⟨z,run,(Effects.Generation.contract_reads read_known w f).success run⟩

end ViveProofs.Inference.Bodies.Group
