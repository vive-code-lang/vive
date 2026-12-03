-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.PrivateInputs
import ViveProofs.Inference.Generation

/-! Discovery may allocate fresh lexical cells and revisit a body. A
    compatible source use contributes exactly its equations. Discovery
    leaves the diagnosis of incompatible uses to ordinary body checking. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

instance : CoeOut (Snapshot old) Data := ⟨Snapshot.toData⟩

structure Language where
  calls : Calls.Scope
  tags : Std.HashSet String

def language (q : Data) : Language :=
  ⟨⟨q.types, none, q.templates, q.signatures⟩, q.tags⟩

abbrev width (q : Data) := q.forest.nodes.size
abbrev bounded (q : Data) := Bounded q.forest.nodes
abbrev fits (q : Data) (σ : Assignment) := Fits q.forest.nodes σ

theorem subscribe_todo (p : Pending old) (i : Var) :
    (p.subscribe i).queue.todo = p.queue.todo := by
  unfold Pending.subscribe
  dsimp only
  split <;> rfl

theorem join_todo (p : Pending old) (i j : Var) :
    (p.join i j).queue.todo = p.queue.todo := by
  unfold Pending.join
  dsimp only
  split <;> rfl

theorem wake_todo (p : Pending old) (i : Var) :
    p.queue.todo ⊆ (p.wake i).queue.todo := by
  unfold Pending.wake
  dsimp only
  split
  · exact fun _ h => h
  · dsimp only
    rw [Std.HashSet.fold_eq_foldl_toList]
    apply List.foldlRecOn (motive := fun pair : List Nat × Array Bool => p.queue.todo ⊆ pair.1)
    · exact fun _ h => h
    · rintro ⟨xs, flags⟩ prior k _
      dsimp only
      split
      · exact prior
      · exact fun _ h => List.mem_cons_of_mem _ (prior h)

structure Growth (q z : Snapshot old) : Prop where
  language : language z = language q
  size : width q ≤ width z
  bounded : bounded z
  replacements : z.deferred = q.deferred
  todo : q.pending.queue.todo ⊆ z.pending.queue.todo
  retains : ∀ σ, fits z σ → fits q σ

theorem Growth.refl {q : Snapshot old} (h : Discovery.bounded q) : Growth (old := old) q q :=
  ⟨rfl, Nat.le_refl _, h, rfl, fun _ hx => hx, fun _ hx => hx⟩

theorem Growth.then (h : Growth q z) (k : Growth z w) : Growth q w :=
  ⟨k.language.trans h.language, Nat.le_trans h.size k.size, k.bounded, k.replacements.trans h.replacements,
    fun _ hx => k.todo (h.todo hx), fun _ hx => h.retains _ (k.retains _ hx)⟩

abbrev Relation (α : Type) := Assignment → α → Prop
def Possible (q : Data) (rule : Relation α) := ∃ σ a, fits q σ ∧ rule σ a

/-- The forward implication extends any compatible source assignment. In
    the converse, compatibility is needed because an inconsistent hint
    can be ignored while discovering a signature. -/
structure Transfer (q z : Snapshot old) (out : Assignment → α) (rule : Relation α) : Prop where
  grows : Growth q z
  complete : ∀ σ a, fits q σ → rule σ a → ∃ τ, fits z τ ∧ AgreesOn (width q) σ τ ∧ out τ = a
  sound : Possible q rule → ∀ σ, fits z σ → rule σ (out σ)

theorem Transfer.then {mid : Assignment → α} {after : Assignment → α → β → Prop}
    (h : Transfer q z mid first) (k : Transfer z w out (fun σ => after σ (mid σ)))
    (stable : Captures (width q) after) :
    Transfer q w out (fun σ b => ∃ a, first σ a ∧ after σ a b) := by
  refine ⟨h.grows.then k.grows, ?_, ?_⟩
  · rintro σ b sat ⟨a, one, two⟩
    obtain ⟨τ, ok, agree, value⟩ := h.complete σ a sat one
    obtain ⟨ρ, last, agree', value'⟩ := k.complete τ b ok (by rw [stable _ _ agree, value]; exact two)
    exact ⟨ρ, last, agree.then h.grows.size agree', value'⟩
  rintro ⟨σ, b, sat, a, one, two⟩ ρ model
  obtain ⟨τ, ok, agree, value⟩ := h.complete σ a sat one
  have possible : Possible z (fun τ => after τ (mid τ)) :=
    ⟨τ, b, ok, by dsimp only; rw [stable _ _ agree, value]; exact two⟩
  exact ⟨mid ρ, h.sound ⟨σ, a, sat, one⟩ ρ (k.grows.retains _ model), k.sound possible ρ model⟩

theorem Transfer.congr (h : Transfer q z out first) (eqv : ∀ σ a, first σ a ↔ second σ a) :
    Transfer q z out second :=
  ⟨h.grows, fun σ a sat yes => h.complete σ a sat ((eqv ..).mpr yes),
    fun ⟨σ, a, sat, yes⟩ τ ok => (eqv ..).mp (h.sound ⟨σ, a, sat, (eqv ..).mpr yes⟩ τ ok)⟩

theorem Transfer.map {out : Assignment → α} (h : Transfer q z out rule) (f : α → β) :
    Transfer q z (fun σ => f (out σ)) (fun σ b => ∃ a, rule σ a ∧ f a = b) := by
  refine ⟨h.grows, ?_, ?_⟩
  · rintro σ b sat ⟨a, one, rfl⟩
    obtain ⟨τ, ok, agree, value⟩ := h.complete σ a sat one
    exact ⟨τ, ok, agree, congrArg f value⟩
  rintro ⟨σ, b, sat, a, one, _⟩ τ model
  exact ⟨_, h.sound ⟨σ, a, sat, one⟩ τ model, rfl⟩

theorem Transfer.pure {q : Snapshot old} (h : bounded q) (out : Assignment → α) :
    Transfer q q out (fun σ b => out σ = b) :=
  ⟨.refl h, fun σ _ sat yes => ⟨σ, sat, AgreesOn.refl _ _, yes⟩, fun _ _ _ => rfl⟩

/-- Conjunction of predicates with no expression result. -/
abbrev Establishes (q z : Snapshot old) (rule : Meaning) :=
  Transfer q z (fun _ => ()) (fun σ _ => rule σ)

theorem Establishes.trivial {q : Snapshot old} (h : bounded q) :
    Establishes q q (fun _ => True) :=
  (Transfer.pure h (fun _ => ())).congr (by simp)

theorem Establishes.then (h : Establishes q z p) (k : Establishes z w t)
    (stable : Captures (width q) t) : Establishes q w (fun σ => p σ ∧ t σ) := by
  apply Transfer.congr (Transfer.then (after := fun σ (_ _ : Unit) => t σ) h k ?_)
  · simp
  · intro σ τ agree
    dsimp only
    rw [stable σ τ agree]

end ViveProofs.Inference.Discovery
