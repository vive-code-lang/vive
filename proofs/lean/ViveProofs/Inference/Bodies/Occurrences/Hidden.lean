-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Leaf

/-! Checking an argument or loop endpoint can first
    look up a simple name. Its value read writes the
    same binding site, subsuming that earlier lookup. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

def Hidden (e : Expr) (q z : Problem) := ∀ {reg ty p σ u}, Value reg e ty p → Wrote z u σ p → Wrote q u σ p
instance : Std.Refl (Hidden e) := ⟨fun _ {_ _ _ _ _} _ s => s⟩
instance : Trans (Hidden e) (Hidden e) (Hidden e) := by
  constructor
  intro q z u a b reg ty p σ t v s
  exact a v (b v s)

theorem unseen {act : Solve α} (h : Silent act) : Relates (Hidden e) act := by
  constructor
  intro q x z hit reg ty p σ u val w
  exact (h.success hit σ).enter w

theorem peek (t : Token) : Relates (Hidden (.name t)) (Elaboration.lookup t) := by
  constructor
  intro q x z ok reg ty p σ u val wrote
  cases val
  have v := (lookup ok σ).2.then wrote
  unfold reference at v ⊢
  rw [←assoc,overwrite] at v
  exact v

scoped macro "conceal" : tactic => `(tactic|
  repeat' first
    | with_reducible exact peek _
    | (apply unseen; silence; done)
    | flow_step Relates.bind)

theorem precheck (e required mode) : Relates (Hidden e) (Calls.checkValue e required mode) := by
  unfold Calls.checkValue
  cases required
  · cases e <;> conceal
  · conceal

@[effect_steps] theorem reserved (name a roots ty) : Silent (Calls.reserve name a roots ty) := by
  unfold Calls.reserve
  silence

end ViveProofs.Inference.Bodies.Occurrences
