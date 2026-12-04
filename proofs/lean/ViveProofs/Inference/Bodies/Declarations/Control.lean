-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Bindings

/-! A typing of the ordinary body erases to a discovery typing.
    Given one complete lexical derivation, every discovery typing
    transports the fresh bindings and return rule to its types. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

theorem erase_list (h : Blocks.Block c w xs stop z ds) (config : c.env = lang.calls.env)
    (shape : ∀ s ∈ xs, Erases allowed s) (map : Resolves allowed hs w) :
    z.procedures = w.procedures ∧ Discovery.Block lang hs c.result w.locals xs z.locals := by
  induction xs generalizing w stop ds with
  | nil => cases h; exact ⟨rfl,.nil⟩
  | cons a xs ih =>
    have fst : Erases allowed a := shape a (.head _)
    cases h with
    | done s =>
      obtain ⟨eq,head⟩ := fst s config map
      exact ⟨eq,.cons head .nil⟩
    | next s tail =>
      obtain ⟨eq,head⟩ := fst s config map
      obtain ⟨eq',last⟩ := ih tail (fun x mem => shape x (.tail _ mem)) (map.transfer eq)
      exact ⟨eq'.trans eq,.cons head last⟩

theorem restore_list (h : Blocks.Block c w xs stop z ds) (config : c.env = lang.calls.env)
    (shape : ∀ s ∈ xs, Restores allowed s) (same : SameKeys w v) (map : Resolves allowed hs v)
    (model : Discovery.Block lang hs ty v.locals xs ns) :
    ∃ u uses, Blocks.Block {c with result := ty} v xs stop u uses ∧ Corresponds z v u ns := by
  induction xs generalizing w v stop ds with
  | nil => cases h; cases model; exact ⟨_,_,.empty,same,rfl,rfl⟩
  | cons a xs ih =>
    have fst : Restores allowed a := shape a (.head _)
    cases model with
    | cons head rest =>
      cases h with
      | done step =>
        cases rest
        obtain ⟨u,ds,s,k⟩ := fst step config same map head
        exact ⟨u,ds,.done s,k⟩
      | next step tail =>
        obtain ⟨u,ds,s,k⟩ := fst step config same map head
        rw [←k.locals] at rest
        obtain ⟨u',ds',last,k'⟩ := ih tail (fun x mem => shape x (.tail _ mem)) k.keys (map.transfer k.procedures) rest
        exact ⟨u',ds ++ ds',.next s last,k.next k'⟩

end ViveProofs.Inference.Bodies.Declarations
