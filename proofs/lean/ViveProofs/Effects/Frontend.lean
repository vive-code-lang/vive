-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Pipeline
import ViveProofs.Effects.Projections

/-! The effect check for a graph of ordinary value modules uses the original
    linked exports, including the declarations in dependencies. -/
namespace ViveProofs.Effects
open Vive.Surface

open Vive.Core.Result (bind_ok)

def providerView (p : Option Provider.Catalog) (o : Frontend.Options) :=
  p.map fun c => {c with access := Provider.Access.ofJson o.providerOptions}

structure Invoked (graph : ModuleGraph) (p : Option Provider.Catalog) (o : Frontend.Options) (f : Frontend) : Prop where
  graph_ : f.graph = graph
  provider : f.provider = providerView p o
  run : ∃ flag single, Pipeline.checkUnits f.linked.units {contextualPositions := flag} (providerView p o) f.linked.publicDeclarations
    {} single o.refusalEvidence = .ok f.toPipeline

abbrev Expanded (g : ModuleGraph) (provider : Option Provider.Catalog) (options : Frontend.Options) (xs : Array UnitSource) :=
  Visibility.Expansion g xs (providerView provider options)
    (Operations.Options.ofWire options.features options.providerOptions)

theorem invoked_link (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    ∃ expanded linked, Expanded graph provider options expanded ∧
      linkGraph {graph with modules := expanded} provider.isSome = .ok linked ∧
      front.linked.publicNames = linked.publicNames ∧ front.linked.publicDeclarations = linked.publicDeclarations ∧ front.linked.units = linked.units ∧
      Invoked graph provider options front := by
  unfold Frontend.admit at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨ops,_,ok⟩ := bind_ok ok
  cases ops with
  | some _ => cases Except.ok.inj ok; contradiction
  | none =>
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨expanded,expand,ok⟩ := bind_ok ok
    obtain ⟨linked,found,ok⟩ := bind_ok ok
    obtain ⟨single,_,ok⟩ := bind_ok ok
    obtain ⟨p,checked,ok⟩ := bind_ok ok
    obtain ⟨result,merge,ok⟩ := bind_ok ok
    let kept := fun (r : Linked) => r.publicNames = linked.publicNames ∧ r.publicDeclarations = linked.publicDeclarations ∧ r.units = linked.units
    have same : kept result := by
      refine Visibility.retaining kept (fun _ => False) merge ?_ (.inl ⟨rfl,rfl,rfl⟩)
      intro f before after step
      dsimp only at step
      split at step
      · split at step
        · cases Except.ok.inj step
          exact ⟨_,rfl,fun h => h.resolve_right id⟩
        · cases step
      · cases Except.ok.inj step
        exact ⟨_,rfl,fun h => h.resolve_right id⟩
    dsimp only at ok
    split at ok <;>
      obtain ⟨_,_,ok⟩ := bind_ok ok <;>
      cases Except.ok.inj ok <;>
      refine ⟨expanded,linked,expand,by simpa using found,same.1,same.2.1,same.2.2,rfl,rfl,?_⟩
    all_goals
      change ∃ flag single, Pipeline.checkUnits result.units {contextualPositions := flag} (providerView provider options) result.publicDeclarations
        {} single options.refusalEvidence = .ok p
      rw [same.2.2,same.2.1]
      exact ⟨_,single,checked⟩

theorem invocation (ok : Frontend.admit graph provider options = .ok front) (ordinary : front.operations = none) :
    Invoked graph provider options front := by
  obtain ⟨_,_,_,_,_,_,_,run⟩ := invoked_link ok ordinary
  exact run

theorem prepared_link (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    ∃ expanded linked, Expanded graph provider options expanded ∧
      linkGraph {graph with modules := expanded} provider.isSome = .ok linked ∧
      front.linked.publicNames = linked.publicNames ∧ front.linked.publicDeclarations = linked.publicDeclarations ∧ front.linked.units = linked.units ∧
      Admits linked.units {} linked.publicDeclarations front.checked := by
  obtain ⟨expanded,linked,read,run,names,exports,units,inv⟩ := invoked_link ok ordinary
  obtain ⟨_,_,check_⟩ := inv.run
  rw [exports,units] at check_
  exact ⟨expanded,linked,read,run,names,exports,units,pipeline check_⟩

theorem prepared_units (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    ∃ expanded linked, Expanded graph provider options expanded ∧
      linkGraph {graph with modules := expanded} provider.isSome = .ok linked ∧
      front.linked.publicDeclarations = linked.publicDeclarations ∧ front.linked.units = linked.units ∧
      Admits linked.units {} linked.publicDeclarations front.checked := by
  obtain ⟨expanded,linked,read,run,_,exports,units,admitted⟩ := prepared_link ok ordinary
  exact ⟨expanded,linked,read,run,exports,units,admitted⟩

theorem prepared (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    ∃ expanded linked, linkGraph {graph with modules := expanded} provider.isSome = .ok linked ∧
      (∀ n, Visibility.Authored graph n → n ∈ linked.publicDeclarations) ∧
      front.linked.publicDeclarations = linked.publicDeclarations ∧ front.linked.units = linked.units ∧
      Admits linked.units {} linked.publicDeclarations front.checked := by
  obtain ⟨expanded,linked,read,found,scope_,units,admission⟩ := prepared_units ok ordinary
  exact ⟨expanded,linked,found,fun _ h => (Visibility.public_iff found).mpr (Visibility.survives h read),
    scope_,units,admission⟩

theorem frontend (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    ∃ expanded linked, linkGraph {graph with modules := expanded} provider.isSome = .ok linked ∧
      Admits linked.units {} linked.publicDeclarations front.checked := by
  obtain ⟨expanded,linked,hit,_,_,_,h⟩ := prepared ok ordinary
  exact ⟨expanded,linked,hit,h⟩

theorem public_declarations (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) (name : Visibility.Authored graph n) :
    n ∈ front.linked.publicDeclarations := by
  obtain ⟨_,_,_,exports,same,_⟩ := prepared ok ordinary
  rw [same]
  exact exports n name

theorem ordinary_frontend (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    Admits front.linked.units {} front.linked.publicDeclarations front.checked := by
  obtain ⟨_,_,_,_,exports,units,h⟩ := prepared ok ordinary
  rwa [units,exports]

/-- In a successful value-module admission, a checked function that had a
    public declaration in any original module reports exactly its declared
    spawn authority. This includes imported functions now marked private. -/
theorem public_bound (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) (member : f ∈ front.checked.functions)
    (original : Visibility.Authored graph f.decl.name.text) :
    "spawn" ∈ f.effects ↔ Declared f := by
  exact (ordinary_frontend ok ordinary).bound member (.inr (.inl (public_declarations ok ordinary original)))

end ViveProofs.Effects
