-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Direct
import ViveProofs.Typing.Producer.Templates

/-! Ground the key operations of the embedded library once, before specializing its recipes. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open ViveProofs.Typing.Producer
open Diagnostics.KeySources (files Derived)

instance : Decidable (Visible d name) := by unfold Visible; infer_instance

instance : Decidable (PreparedKeys d) := by unfold PreparedKeys Grounded CommandsOf; infer_instance

def Library := ∀ parsed, Vive.Frontend.fromFiles files = .ok parsed → ∀ d ∈ parsed.program.procs, PreparedKeys d ∧ Templates.Header d

theorem Library.headers (_lib : Library) : Templates.Library := Templates.supplied

def read : Result (PLift Library) :=
  match h : Vive.Frontend.fromFiles files with
  | .error e => .error e
  | .ok p =>
    if known : ∀ d ∈ p.program.procs, PreparedKeys d ∧ Templates.Header d then
      .ok ⟨fun _ eq => Except.ok.inj (h.symm.trans eq) ▸ known⟩
    else .error "expected concrete structural key templates with resolved operations"

private theorem derived (ok : ∀ d ∈ lib.procs, PreparedKeys d) (h : Derived lib rs name req d) : PreparedKeys d := by
  cases h with
  | owned => exact owned _ _ _ _
  | pipeline => exact pipeline ..
  | integer => exact integer_worker _ _ _
  | record => exact record_worker _ _ _ _
  | @template src kind ty found =>
    have valid := ok _ (List.mem_of_find?_eq_some found)
    refine ⟨?_,valid.2⟩
    intro line mem
    refine (valid.1 _ mem).mono ?_
    intro place held
    apply visible_iff.mpr
    change (place,Ty.word) ∈ layout src
    exact visible_iff.mp held

theorem generated (h : Keys.generate records req name = .ok workers) (member : d ∈ workers)
    (sources : req = [] ∨ Library) : PreparedKeys d := by
  rcases sources with rfl|sources
  · change Except.ok [] = .ok workers at h
    cases h; contradiction
  have valid : ∀ d ∈ Diagnostics.KeySources.captured.procs, PreparedKeys d := by
    intro _ mem
    obtain ⟨lib,parsed,d,hit,rfl⟩ := Diagnostics.KeySources.recipeOrigin mem
    obtain ⟨ok,headers⟩ := sources lib parsed d hit
    rw [Templates.recipe_eq headers]
    exact ok
  obtain ⟨_,_,recipe⟩ := (Diagnostics.KeySources.generated h).member member
  exact derived valid recipe

end ViveProofs.Execution.Specialization
