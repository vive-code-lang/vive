-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Call
import ViveProofs.Wire.Component

/-! Canonical linker names are injective for the combination of authored identifiers and dotted frame call projections. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Effects.Link (resolvedName same_owner resolved_simple simple_clear Distinguishes unique_keys labels keys)
open ViveProofs.Effects.Symbols (Simple avoids)
open Inference.Persistence (Plain)
open Vive.Identifier (component)

def Label (n : String) := Simple n ∨ Qualified n

def encoded (owner_ name : String) := "$call_" ++ component owner_ ++ "_" ++ component name

private theorem encoded_inj (eq : encoded x a = encoded y b) : x = y ∧ a = b := by
  have span : (component x).toList ++ '_' :: (component a).toList = (component y).toList ++ '_' :: (component b).toList := by
    simpa [encoded,List.append_assoc] using congrArg String.toList eq
  obtain ⟨name,tail⟩ := ViveProofs.Wire.Component.boundary span
  exact ⟨name,ViveProofs.Wire.Component.injective.mp (congrArg String.mk (List.cons.inj tail).2)⟩

private theorem marked (x a) : ¬ Plain (encoded x a) := by simp [Plain,encoded]

private theorem qualified (has : (Resolve.Names.collect g).qualifiedTypes) (dot : Qualified d.name.text) :
    resolvedName g u d = encoded u.parsed.name.text d.name.text := by
  have yes : d.name.text.contains '.' := by
    cases h : d.name.text.contains '.' with
    | false => exact ((avoids _ _).mp h dot).elim
    | true => rfl
  simp [resolvedName,Resolve.Names.canonical,encoded,has,yes]

private theorem resolved (u_ : u ∈ g.modules) (v_ : v ∈ g.modules)
    (x : Plain u.parsed.name.text) (y : Plain v.parsed.name.text) (l : Label d.name.text) (r : Label e.name.text)
    (eq : resolvedName g u d = resolvedName g v e) : u.parsed.name.text = v.parsed.name.text ∧ d.name.text = e.name.text := by
  by_cases has : (Resolve.Names.collect g).qualifiedTypes
  · rcases l with left | left <;> rcases r with right | right
    · exact resolved_simple u_ v_ left right eq
    · rw [qualified has right] at eq
      exact (marked _ _ (eq ▸ simple_clear x left)).elim
    · rw [qualified has left] at eq
      exact (marked _ _ (eq.symm ▸ simple_clear y right)).elim
    · rw [qualified has left,qualified has right] at eq
      exact encoded_inj eq
  · exact ⟨same_owner u_ v_ (fun h => (has h).elim) (fun h => (has h).elim),
      by simpa [resolvedName,has] using eq⟩

structure Labels (g : ModuleGraph) : Prop where
  owners : (ViveProofs.Parser.Capture.names g.modules).Nodup
  names : ∀ u ∈ g.modules, Plain u.parsed.name.text
  distinct : ∀ u ∈ g.modules, (labels u.parsed.declarations).Nodup
  spellings : ∀ u ∈ g.modules, ∀ n ∈ labels u.parsed.declarations, Label n

theorem Labels.unique (h : Labels g) : (keys g).Nodup := by
  refine unique_keys ?_ h.owners h.distinct
  intro u a d x v b e y
  apply resolved a b (h.names u a) (h.names v b)
  · exact h.spellings u a _ (List.mem_map.mpr ⟨d,Array.mem_toList.mpr x,rfl⟩)
  · exact h.spellings v b _ (List.mem_map.mpr ⟨e,Array.mem_toList.mpr y,rfl⟩)

theorem Labels.work (h : Labels g) (link : linkGraph g lib = .ok out) : Headers.UniqueNames (workList out.units) := by
  have pairs := List.Pairwise.sublist (Effects.Link.work_names out.units) ((Effects.Link.linked_keys link).symm ▸ h.unique)
  intro a mem b hit eq
  exact Effects.Link.unique_key _ _ pairs (Array.mem_toList.mpr mem) (Array.mem_toList.mpr hit) eq

end ViveProofs.Inference.Origins.Mixed
