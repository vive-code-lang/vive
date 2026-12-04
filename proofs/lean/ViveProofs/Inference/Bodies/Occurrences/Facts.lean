-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Input
import ViveProofs.Inference.Bodies.Occurrences.Quiet

/-! A newly allocated cell realizes its optional type
    annotation. Equating two in-scope cells makes
    their ground values agree in every later model. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

theorem fresh_type {q : Problem} (h : Ready q) (plain : Ordinary q.env t)
    (ok : Parser.Reads (fresh (some t)) q v z) :
    (∃ cs, Change q z cs) ∧ v < z.store.size ∧ ∀ σ, Model z.store σ → σ v = t := by
  have one := fresh_defines (ctx := fun _ => ()) (want := some t) h (by simpa)
  unfold Parser.Reads at ok
  rw [ok] at one
  obtain ⟨cs,prod⟩ := one
  exact ⟨⟨cs,prod.state⟩,prod.result,fun σ m => ((prod.sound σ m).1 t rfl).symm⟩

theorem joining {q : Problem} (h : Ready q) (x : i < q.store.size) (y : j < q.store.size)
    (ok : Parser.Reads (unify s i j) q () z) (m : Model z.store σ) : Ready z ∧ σ i = σ j := by
  have d := equate_defines (site := s) (e := .equal i j) (ctx := id) (predicate := fun σ => σ i = σ j)
    h ⟨x,y⟩ trivial (fun _ => Iff.rfl)
  unfold Parser.Reads unify at ok
  rw [ok] at d
  obtain ⟨_,p⟩ := d
  exact ⟨p.state.ready,(p.sound σ m).1⟩

theorem unified {q : Problem} (h : Ready q) (x : i < q.store.size) (y : j < q.store.size)
    (ok : Parser.Reads (unify s i j) q () z) (m : Model z.store σ) : σ i = σ j := (joining h x y ok m).2

theorem literal_type {q : Problem} (ok : Parser.Reads (fresh (some t)) q v z) (m : Model z.store σ)
    (valid : Valid q.store) : σ v = t := by
  cases ok
  exact (((represents_model valid).fresh (some t)).2.2.2.models σ).mp m |>.2 t rfl

end ViveProofs.Inference.Bodies.Occurrences
