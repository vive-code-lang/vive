-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Preparation.Stages
import ViveProofs.Effects.Package.Emission.Query

/-! The actual package preparation result publishes the checked
    logical headers following resident loan and carrier resolution. -/
namespace ViveProofs.Effects.Package.Emission
open Vive.Surface.Package
open ViveProofs.Json (field?)
open Signatures (qualified)

theorem prepared_field (run : Preparation.Run i provider retain deps t out) (key_ : String) :
    field? out.logical key_ = (pick i.modules key_).map (fun m => (view i.scope t.checked.env m).api) := by
  rw [run.logical,Preparation.Stages.published,field]

theorem prepared (read : prepare i provider retain deps = .ok result) (pick_ : pick i.modules m.origin = some m) :
    Sent result.logical m := by
  obtain ⟨t,run⟩ := Preparation.stages read
  exact ⟨i.scope,t.checked.env,by rw [prepared_field run,pick_]; rfl⟩

theorem prepared_header (read : prepare i provider retain deps = .ok result) (members : Loaded i.scope i.modules)
    (mem : m ∈ i.modules) : Sent result.logical m := prepared read (selects mem (owned members mem))

/-- The compact result queried from the prepared logical metadata
    reports the selected public member's original ordered grant. -/
theorem prepared_query (read : prepare i provider retain deps = .ok result) (members : Loaded i.scope i.modules)
    (mem : m ∈ i.modules) (src : f ∈ Transport.exported m)
    (req : request = none ∨ request = some (qualified m f.name.text))
    (ok : callableSignatures m.package result.logical request = .ok report) :
    Transport.Reported report (qualified m f.name.text) (Transport.effects f) :=
  (prepared_header read members mem).query src req ok

end ViveProofs.Effects.Package.Emission
