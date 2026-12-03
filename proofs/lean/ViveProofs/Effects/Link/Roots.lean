-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Graph

namespace ViveProofs.Effects.Link
open Vive.Surface
open Symbols (Simple)

private theorem root_key (s : Simple n) : (Resolve.Names.collect g).canonical g.root n false = n := by
  simp [Resolve.Names.canonical,(Symbols.avoids _ _).mpr s.2,Symbols.root]

private theorem public_root (read : Expanded g provider opts xs) (unit : u ∈ g.modules)
    (root : u.parsed.name.text = g.root) (member : d ∈ u.parsed.declarations)
    (fn : d.value = .function src) (pub : d.isPublic) : Visibility.PublicRoot {g with modules := xs} d.name.text := by
  obtain ⟨v,mem,origin⟩ := Visibility.Expansion.kept read unit
  have same : v.parsed.name.text = g.root := by rw [origin.name,root]
  exact ⟨v,mem,d,origin.kept d member (by simp [Visibility.Unprojected,fn]),
    by simp [Visibility.eligible,fn,pub,same,Resolve.isType],d.name,by simp [Resolve.members,fn],rfl⟩

/-- The public lookup for a concrete root procedure returns its exact
    checked key, equal to the source spelling. -/
theorem restored_root (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g provider opts = .ok front)
    (decl : Published g provider opts u d src front.checked row fn) (root : u.parsed.name.text = g.root)
    (pub : d.isPublic) : row.decl.name.text = d.name.text ∧ front.linked.publicNames[d.name.text]? = some row.decl.name.text := by
  have simple := ((restored_names load decl.source.unit).heading d decl.source.source src decl.source.value).1
  have k : row.decl.name.text = d.name.text := by
    rw [decl.name,Symbols.outputName,root]
    simp [Symbols.canonical,Resolve.Names.canonical,(Symbols.avoids _ _).mpr simple.2]
  obtain ⟨xs,link,read,run,export_ ,_⟩ := prepared_link ok (ordinary_of_member ok decl.member)
  have root_ := public_root read decl.source.unit root decl.source.source decl.source.value pub
  have found := (Visibility.root_iff run).mpr root_
  rw [root_key simple] at found
  exact ⟨k,by rw [k,export_]; exact found⟩

end ViveProofs.Effects.Link
