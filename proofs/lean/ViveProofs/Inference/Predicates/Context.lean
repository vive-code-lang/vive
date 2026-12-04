-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Context

/-! An operand can be checked against a fixed type
    represented by a previously allocated cell. The held
    type persists throughout successful expression checks. -/
namespace ViveProofs.Inference.Predicates
open Vive.Surface Vive.Surface.Elaboration Unification

structure Holds (q : Problem) (v : Var) (t : Ty) : Prop where
  bound : v < q.store.size
  value : ∀ σ, Model q.store σ → σ v = t

theorem Holds.grow (h : Holds q v t) (step : Change q z cs phase) : Holds z v t :=
  ⟨Nat.lt_of_lt_of_le h.bound step.size,fun σ m => h.value σ (step.preserves σ m)⟩

theorem hold (h : Generated variableRead q ctx (Rule.anchor (some ty)) v z cs) : Holds z v ty :=
  ⟨h.result,fun σ m => ((h.sound σ m).1 ty rfl).symm⟩

theorem Holds.check {basis : Basis γ} (h : Holds q v t) (reads : InContext e spec basis) (ready : basis.supports q) :
    Defines variableRead q (basis.read q) (ascribed (spec q.path) t) (expression e (some v) q) :=
  (reads q v ready h.bound).congr_model (by
    intro σ model ty ds
    simp [Basis.withType,contextual,ascribed,h.value σ model])

theorem Holds.note (h : Holds q v t) (ready : Ready q) (ctx : Assignment → γ) (site : Site) :
    Defines variableRead q ctx (Rule.value fun _ => t) (Elaboration.note site v none q) := by
  have r := note_var (ctx := fun σ => σ v) (pick := id) ready h.bound (fun _ => rfl) site
  exact r.congr_model (fun σ m => by simp [Rule.value,h.value σ m])

end ViveProofs.Inference.Predicates
