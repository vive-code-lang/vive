-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Direct
import ViveProofs.Diagnostics.KeySources.Generation

/-! VC-018. Each derived worker has a canonical instruction location and no fault rows. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

theorem Derived.source {name : Naming} (r : Derived rs name request out) :
    Direct (name request.1 request.2) out := by
  cases r with
  | owned => exact KeySources.owned ..
  | pipeline => exact KeySources.pipeline ..
  | integer => exact KeySources.integer ..
  | owner => exact KeySources.owner ..
  | @record rec kind sym ts found =>
    have spelling_ : rec.name = sym := by simpa using List.find?_some found
    subst sym
    exact KeySources.record ..

theorem source (run : Keys.generate records requests name = .ok out) (mem : q ∈ out) :
    ∃ request ∈ requests, Direct (name request.1 request.2) q := by
  obtain ⟨req,member,role⟩ := (generated run).member mem
  exact ⟨req,member,role.source⟩

end ViveProofs.Diagnostics.KeySources
