-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Decision

/-! Possible source reports depend on the set of
    procedures and their supplied signatures. Any
    permutation admits the same reports for each
    original declaration. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Group (EqualMembers)
open Headers (specification)
open Checking (Scalars Plain)
open Setup (Computes)

theorem possible_same (h : EqualMembers ws vs) : Possible s ws = Possible s vs := by
  unfold Possible Declarations.Typing Output.Typing Group.Whole
  unfold EqualMembers at h
  simp only [Array.mem_toList,h]

theorem chosen_same (h : EqualMembers ws vs) : Chosen s ws = Chosen s vs := by unfold Chosen; rw [possible_same h]

theorem complete_same (h : EqualMembers ws vs) : Complete s ws ↔ Complete s vs := by
  unfold Complete
  rw [chosen_same h]
  unfold EqualMembers at h
  simp only [h]

theorem reordered {ws vs : Array Work} (src : Plain (specification ws env ts) ws r)
    (scalar : Scalars env) (views : ViewInputs ws r) (perm : ws.toList.Perm vs.toList)
    (ok : Computes ws env ext ts rows z) : ∃ ys u, Computes vs env ext ts ys u := by
  cases r with
  | false =>
    obtain ⟨ys,u,run,_⟩ := Checking.order src scalar perm ok
    exact ⟨ys,u,run⟩
  | true =>
    obtain ⟨ys,u,run,_⟩ := Replacements.order src scalar (views rfl) perm ok
    exact ⟨ys,u,run⟩

theorem accepted_same {ws vs : Array Work} (src : Plain (specification ws env ts) ws r)
    (scalar : Scalars env) (views : ViewInputs ws r) (perm : ws.toList.Perm vs.toList)
    (ok : Accepts (specification ws env ts) ws ext) : Accepts (specification vs env ts) vs ext := by
  have eq : EqualMembers ws vs := fun _ => Array.mem_toList.symm.trans (perm.mem_iff.trans Array.mem_toList)
  have scheme := Headers.specification_same (ts := ts) (env := env) src.1.distinct.unique eq
  have shape := Replacements.permuted src perm
  rw [scheme] at shape
  obtain ⟨_,_,g⟩ := (solved src scalar views).mpr ok.1
  obtain ⟨_,_,next⟩ := reordered src scalar views perm g
  exact ⟨Checking.sound shape next,scheme ▸ (complete_same eq).mp ok.2⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
