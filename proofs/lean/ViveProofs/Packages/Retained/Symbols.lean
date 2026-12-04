-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Retained.Names
import ViveProofs.Packages.Retained.Namespace
import ViveProofs.Packages.Preparation.Names
import ViveProofs.Packages.WorkerLookup

/-! VC-017. Local names are unique after specialization. Native rebasing
    sends each original instance to its package symbol and leaves key
    helpers at their generated names. -/
namespace ViveProofs.Packages.NativeWorkers
open Vive.Core Vive.Compiler.Package
open ViveProofs.Typing.Producer.Templates (Library)
open Inputs (Distinct)

namespace Basis
variable {p g : Checked} {w : Workers} {prov : Bindings}
variable (basis : Basis p roots trust archive w g prov)
include basis
local notation "xs" => assignments p g w.named prov

private theorem worker (hit : q ∈ g.procs) : Unassigned w.named q.decl.name ∨ ∃ a ∈ xs, q.decl.name = a.name := by
  by_cases absent : ∃ i, Identifies w.named q.decl.name i
  · obtain ⟨_,id_⟩ := absent
    obtain ⟨_,_,key⟩ := basis.resolve hit id_
    exact .inr ⟨_,key,rfl⟩
  exact .inl (fun _ h => absent ⟨_,h⟩)

theorem exclusive : Reselection.Exclusive g w.index.change := by
  intro q m r t eq
  have same : q.decl.name = r.decl.name := by
    rcases basis.worker m with qgen|⟨a,ma,qa⟩ <;> rcases basis.worker t with rgen|⟨b,mb,rb⟩
    · simpa [basis.generated _ qgen,basis.generated _ rgen] using eq
    · rw [basis.generated _ qgen,rb,basis.change mb] at eq
      exact (basis.disjoint q m qgen b mb eq).elim
    · rw [basis.generated _ rgen,qa,basis.change ma] at eq
      exact (basis.disjoint r t rgen a ma eq.symm).elim
    · rw [qa,rb,basis.change ma,basis.change mb] at eq
      rw [qa,rb,basis.same (basis.origin ma).index (basis.origin mb).index]
      exact basis.recover mb ma eq
  have read := WorkerLookup.specialized basis.selected
  exact Option.some.inj ((read q m).symm.trans (same ▸ read r t))

private theorem renamedNames : w.graph.procs.map (·.decl.name) = g.procs.map (fun q => w.index.change q.decl.name) := by
  rw [basis.renamed,WorkerIndex.rename,List.map_map]
  rfl

/-- Each local declaration has its own native name after selection,
    including methods instantiated by a linked archive. -/
theorem distinct (lib : Library) : Distinct w.graph := by
  rw [Distinct,basis.renamedNames]
  have un := Preparation.selected_names lib basis.selected
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := List.pairwise_map.mp un)
  intro q r m t ne eq
  exact ne (congrArg (fun q : CheckedProc => q.decl.name) (basis.exclusive q m r t eq))

end Basis
end ViveProofs.Packages.NativeWorkers
