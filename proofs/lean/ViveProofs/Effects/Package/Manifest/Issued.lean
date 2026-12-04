-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest.Declarations
import ViveProofs.Inference.Package.Archive.Collection

/-! Source acquisition retains the isolated declaration, authored
    text and rigid check for every public numeric scheme. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open Inference.Package (Payload)
open Inference.Package.Archive (Wanted)

def RecordsSchemes (src : Option ParsedModule) (path text : String) (m : Interface) :=
  ∀ u, src = some u → ∀ d ∈ u.declarations, Wanted true d →
    ∃ t, Payload path (Authoring.Document.ofString text) u d t ∧ m.schemes[d.name.text]? = some t

theorem RecordsSchemes.none : RecordsSchemes none path text m := by simp [RecordsSchemes]

theorem RecordsSchemes.later (read : RecordsSchemes src path text m) (step : Catalog.Extends m xs out ts) :
    RecordsSchemes src path text out := by
  intro u loaded d hit pub
  obtain ⟨t,post,slot⟩ := read u loaded d hit pub
  exact ⟨t,post,step.schemes _ _ slot⟩

theorem collected_schemes (pass : Interface.collect m u path true text = .ok out) : RecordsSchemes (some u) path text out := by
  intro src eq d hit pub
  cases Option.some.inj eq
  exact (Inference.Package.Archive.collected pass).issued (Array.mem_toList.mpr hit) pub

theorem optional_schemes {src : Option ParsedModule}
    (pass : src.elim (pure m) (fun u => Interface.collect m u path true text) = .ok out) : RecordsSchemes src path text out := by
  cases src
  · exact .none
  · exact collected_schemes pass

end ViveProofs.Effects.Package.Manifest
