-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Close

/-! A pass which returns an immediate value succeeds
    after solving exactly when the selected source
    family has that result and a common valid trace. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem solved_value (h : Issued (unchanged α) q ctx spec_ x z cs hs phase) (init : FreshBody q) :
    (∃ u, solveConstraints z = .ok () u ∧ x = t) ↔ Solved z (fun _ => x) t := by
  constructor
  · exact fun ⟨u,run,eq⟩ => ⟨u,run,fun _ _ => eq⟩
  rintro ⟨u,run,eq⟩
  have rep := representation h.move.ready.valid (h.move.same.needs.trans init.noRequirements)
    (h.records.allocated init.noHints h.scoped) run
  obtain ⟨σ,m⟩ := (represents_model rep.valid).satisfiable
  exact ⟨u,run,eq σ m⟩

theorem Describes.close_result {action : Solve α} (pass : Describes (unchanged α) q ctx spec_ (action q) phase)
    (init : FreshBody q) :
    Returns (closeResult action q) t ↔ Principal (Inference.Alternatives q ctx) spec_ q.env t := by
  unfold closeResult
  change Returns (EStateM.bind action _ q) _ ↔ _
  rw [EStateM.bind]
  cases run : action q with
  | error e z =>
    rw [run] at pass
    constructor
    · rintro ⟨_,h⟩; cases h
    · rintro ⟨ds,⟨⟨_,⟨σ,m,rfl⟩,hs,src,_⟩,_⟩,_⟩
      exact (pass σ (t,hs) ds m src).elim
  | ok v z =>
    rw [run] at pass
    obtain ⟨cs,hs,made⟩ := pass
    have r := (solved_value made init (t := t)).trans (made.solved init)
    rw [←r]
    change Returns (EStateM.bind solveConstraints (fun _ => pure v) z) t ↔ _
    rw [EStateM.bind]
    cases solveConstraints z <;> simp [Returns,pure,EStateM.pure]

end ViveProofs.Inference.Bodies.Conversions
