-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Instantiation

/-! The fast declaration-order pass ranks every syntactic nominal dependency. Induction over the reported levels justifies layout after substitution, including nested arguments. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Check.NominalGrowth

private theorem header (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank)
    (embed : Embeds rs target) (n : String) (has : n ∈ rs.map Record.name) : Parametric target n := by
  obtain ⟨r,m,same⟩ := List.mem_map.mp has
  intro ts args
  rw [←same]
  apply (embed _ m).nominal
  intro slot known_
  apply instantiate (assigned r.params args)
  intro k dep
  exact header unique h embed k (prerequisite unique h m known_ dep).1
termination_by height rs rank n
decreasing_by rw [←same];exact (prerequisite unique h m known_ dep).2

theorem dependency_in (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank)
    (embed : Embeds rs target) : Supplies rs target :=
  fun _ m => header unique h embed _ (List.mem_map_of_mem m)

theorem dependency (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank) : Layouts rs :=
  (dependency_in unique h (.self unique)).layouts

end ViveProofs.Cost.Inline
