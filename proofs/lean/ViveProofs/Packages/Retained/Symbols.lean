-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Rendering
import ViveProofs.Packages.Resolution.Arity
import ViveProofs.Packages.Retained.Names
import ViveProofs.CoreSyntax.Types.Rendering
import ViveProofs.Packages.Resolution.Arity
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

def Decodable (xs : List Assignment) := ∀ a ∈ xs, Basis.Recoverable xs a

private theorem choice {xs : List α} {f : α → β} (un : (xs.map f).Nodup)
    (ma : a ∈ xs) (mb : b ∈ xs) (eq : f a = f b) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mb
  have apart := List.pairwise_iff_getElem.mp (List.pairwise_map.mp un)
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact (apart i j hi hj lt eq).elim
  · rfl
  · exact (apart j i hj hi gt eq.symm).elim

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

theorem exclusive (known : Decodable xs) : Reselection.Exclusive g w.index.change := by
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
      exact known b mb a ma eq
  have read := WorkerLookup.specialized basis.selected
  exact Option.some.inj ((read q m).symm.trans (same ▸ read r t))

private theorem renamedNames : w.graph.procs.map (·.decl.name) = g.procs.map (fun q => w.index.change q.decl.name) := by
  rw [basis.renamed,WorkerIndex.rename,List.map_map]
  rfl

theorem distinct_iff (lib : Library) : Distinct w.graph ↔ Decodable xs := by
  rw [Distinct,basis.renamedNames]
  constructor
  · intro un a ma b mb eq
    obtain ⟨q,m,qa,_⟩ := (basis.origin ma).selected
    obtain ⟨r,t,rb,_⟩ := (basis.origin mb).selected
    have same : w.index.change r.decl.name = w.index.change q.decl.name := by rw [rb,qa,basis.change ma,basis.change mb,eq]
    rw [←basis.same (basis.origin mb).index (basis.origin ma).index,←rb,←qa,choice un t m same]
  · intro known
    have un := Preparation.selected_names lib basis.selected
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := List.pairwise_map.mp un)
    intro q r m t ne eq
    exact ne (congrArg (fun q : CheckedProc => q.decl.name) (basis.exclusive known q m r t eq))

/-- Applies to generic source deployments when their same-name instances
    have a fixed arity and unambiguous concrete type spellings. -/
theorem typed_names (lib : Library)
    (types : ∀ i j, Instances.Needed p (roots.map Instances.concrete) i → Instances.Needed p (roots.map Instances.concrete) j →
      i.name = j.name → i.types.length = j.types.length ∧ Symbol.Labels i.types j.types) : Distinct w.graph := by
  apply (basis.distinct_iff lib).mpr
  intro a m
  exact basis.typed_identity m (fun _ hit same => types _ _ hit (basis.origin m).instance_ same)

theorem source_names (lib : Library) (ok : check raw = .ok p)
    (labels : ∀ i j, Instances.Needed p (roots.map Instances.concrete) i → Instances.Needed p (roots.map Instances.concrete) j →
      i.name = j.name → Symbol.Labels i.types j.types) : Distinct w.graph := by
  apply basis.typed_names lib
  intro i j a b same
  exact ⟨(Resolution.source_arity ok basis.selected a).agree (Resolution.source_arity ok basis.selected b) same,
    labels i j a b same⟩

/-- Re-parsability of the selected type arguments in one alias-free
    scope suffices. The original witnesses may use different spellings,
    aliases for a range width or unnormalized whitespace. -/
theorem parsed_names (lib : Library) (ok : check raw = .ok p)
    (clean : CoreSyntax.Types.Rendering.Scope scope)
    (labels : ∀ i ∈ w.named.map Prod.fst, ∀ t ∈ i.types, ∃ src, scope.resolve [] src = .ok t) : Distinct w.graph := by
  by_cases plain : w.named = []
  · exact Retained.worker_names basis plain
  have printed {i} (hit : Instances.Needed p (roots.map Instances.concrete) i) {t} (mem : t ∈ i.types) :
      CoreSyntax.Types.Rendering.Printed scope t := by
    have m := (basis.inventory.needed i).mpr hit
    rw [Instances.inventory,if_neg (mt List.isEmpty_iff.mp plain)] at m
    obtain ⟨_,read⟩ := labels i m t mem
    exact CoreSyntax.Types.Rendering.printed_of_resolve clean read
  exact basis.source_names lib ok (fun _ _ a b _ _ t _ u => (printed a t).unique (printed b u))

/-- A graph that needs only concrete source instances may still use the
    numbered path when it synthesizes helpers or prunes dead PCs. -/
theorem concrete_names (lib : Library)
    (plain : ∀ i ∈ w.named.map Prod.fst, i.types = []) : Distinct w.graph := by
  apply (basis.distinct_iff lib).mpr
  intro a m
  apply basis.concrete_identity m
  rcases (basis.origin m).index with ⟨_,id_⟩|hit
  · rw [id_]; rfl
  exact plain _ (List.mem_map.mpr ⟨_,hit,rfl⟩)

end Basis
end ViveProofs.Packages.NativeWorkers
