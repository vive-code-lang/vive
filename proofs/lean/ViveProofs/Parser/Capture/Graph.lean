-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Connected

/-! Observable properties of the reconstructed module graph. The
    first unit is the captured entry. Every dependency has one
    physical target, every module is reachable from the entry, and
    following imports never returns to the same file. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ModuleCapture ModuleGraph)
open Vive.Surface.ModuleGraph (restore)
open Relation (TransGen)

structure Provenance (c : ModuleCapture) (docs : Documents) (g : ModuleGraph) : Prop where
  entry : ∃ u, g.modules[0]? = some u ∧ u.label = c.entry ∧ g.root = u.parsed.name.text
  origin : ∀ u ∈ g.modules, Origin c docs g.frames u
  links : ∀ f ∈ g.logicalFiles, Link c g.modules f
  files : ∀ u ∈ g.modules, (u.label,u.path) ∈ g.logicalFiles
  pathsUnique : (paths g.modules).Nodup
  namesUnique : (names g.modules).Nodup
  sameFile : ∀ u ∈ g.modules, ∀ v ∈ g.modules, u.path = v.path → u = v
  disk : g.disk = ∅
  resolved : Resolved g
  connected : Connected g
  wellFounded : WellFounded (Dependency g)

theorem Closure.provenance (c : Closure cap docs g) : Provenance cap docs g := by
  obtain ⟨s,reach,done,rfl⟩ := closure_iff.mp c
  exact ⟨reach.rootUnit done,reach.supplied,reach.links.1,reach.links.2,reach.index.pathsUnique,
    reach.index.namesUnique,fun _ l _ r e => reach.index.samePath l r e,reach.disk,
    reach.targets done,reach.connected done,reach.wellFounded done⟩

theorem restore_provenance (h : restore c docs = .ok g) : Provenance c docs g := (restore_iff.mp h).provenance

theorem Provenance.uniqueTarget (h : Provenance c docs g) (one : Target g d a) (two : Target g d b) : a = b := by
  have x := (h.links _ one.2.1).1
  have y := (h.links _ two.2.1).1
  exact h.sameFile _ one.1 _ two.1 (Option.some.inj (x.symm.trans y))

private theorem noSelf (h : Acc r x) : ¬r x x := by
  induction h with
  | intro u _ ih => intro loop; exact ih u loop loop

theorem Provenance.noCycle (h : Provenance c docs g) (path : String) : ¬TransGen (Dependency g) path path :=
  noSelf (h.wellFounded.transGen.apply path)

private theorem Provenance.present (h : Provenance c docs g) (path : TransGen (Dependency g) a b) :
    a ∈ paths g.modules := by
  induction path with
  | single edge =>
    obtain ⟨_,_,_,_,_,file⟩ := edge
    obtain ⟨u,member,name⟩ := (h.links _ file).2
    exact List.mem_map.mpr ⟨u,Array.mem_toList.mpr member,name⟩
  | tail _ _ ih => exact ih

/-- The published paths are exactly the reflexive transitive closure
    of the entry under ordinary module imports. -/
theorem Provenance.paths_iff (h : Provenance c docs g) :
    path ∈ paths g.modules ↔ Descendant g path g.modules[0]!.path := by
  constructor
  · rintro mem
    obtain ⟨u,member,rfl⟩ := List.mem_map.mp mem
    exact h.connected u (Array.mem_toList.mp member)
  · rintro (rfl | edge)
    · obtain ⟨_,at_,_⟩ := h.entry
      obtain ⟨live,_⟩ := Array.getElem?_eq_some_iff.mp at_
      rw [getElem!_pos g.modules 0 live]
      exact List.mem_map.mpr ⟨_,Array.mem_toList.mpr (Array.getElem_mem live),rfl⟩
    · exact h.present edge

end ViveProofs.Parser.Capture
