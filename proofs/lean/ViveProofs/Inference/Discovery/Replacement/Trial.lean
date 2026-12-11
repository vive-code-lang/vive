-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Actions

/-! A pending replacement relates two slots that were open when the
    assignment was read. The trial forest interprets their joint
    equalities, including chains anchored later in the same body. -/

namespace ViveProofs.Inference.Discovery.Replacement

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

abbrev Edge := Var × Var

def Scoped (n : Nat) (edges : List Edge) := ∀ p ∈ edges, p.1 < n ∧ p.2 < n
def agrees (σ : Assignment) (edge : Edge) := σ edge.1 = σ edge.2
def equations (edges : List Edge) (σ : Assignment) := ∀ p ∈ edges, agrees σ p

def joint (forest : Forest) (edges : List Edge) (σ : Assignment) := Fits forest.nodes σ ∧ equations edges σ

def forced (f : Forest) (edges : List Edge) (i : Var) (ty : Ty) := ∀ σ, joint f edges σ → σ i = ty

private theorem learn_possible (f : Forest) (edge : Edge) (b : Bounded f.nodes)
    (allocated : edge.1 < f.nodes.size ∧ edge.2 < f.nodes.size)
    (ok : ∃ σ, Fits f.nodes σ ∧ agrees σ edge) :
    Correct f (fun σ => agrees σ edge) (.ok (f.learn edge.1 edge.2).1) := by
  rcases learn_correct f edge.1 edge.2 b allocated.1 allocated.2 with h | error
  · exact h
  · obtain ⟨σ, fits, eq⟩ := ok
    exact (error.1 σ fits eq).elim

theorem trial_exact (edges : List Edge) (h : Bounded f.nodes) (allocated : Scoped f.nodes.size edges)
    (compatible : ∃ σ, joint f edges σ) :
    Correct f (equations edges) (.ok (replacementTypes f edges)) := by
  induction edges generalizing f with
  | nil => exact ⟨rfl, h, by simp [equations, replacementTypes]⟩
  | cons x xs ih =>
    obtain ⟨σ, model, every⟩ := compatible
    have eq := every x (by simp)
    have one := learn_possible f x h (allocated _ (by simp)) ⟨σ, model, eq⟩
    have tail := ih one.2.1 (fun p mem => one.1.symm ▸ allocated p (List.mem_cons_of_mem _ mem))
      ⟨σ, (one.2.2 _).mpr ⟨model, eq⟩, fun p mem => every p (List.mem_cons_of_mem _ mem)⟩
    refine ⟨tail.1.trans one.1, tail.2.1, ?_⟩
    intro τ
    change Fits (replacementTypes (f.learn x.1 x.2).1 xs).nodes τ ↔ _
    rw [tail.2.2, one.2.2]
    simp [equations, and_assoc]

theorem observed_iff (f : Forest) (i : Var) (ty : Ty) :
    observedType f i = some ty ↔ ∀ σ, Fits f.nodes σ → σ i = ty := by
  simpa [observedType, (f.find i).trace.types] using Unification.known_iff f i ty

theorem trial_iff (edges : List Edge) (h : Bounded f.nodes) (allocated : Scoped f.nodes.size edges)
    (compatible : ∃ σ, joint f edges σ) (i : Var) (ty : Ty) :
    observedType (replacementTypes f edges) i = some ty ↔ forced f edges i ty := by
  rw [observed_iff]
  simp only [(trial_exact edges h allocated compatible).2.2, forced, joint]

/-- A component may contribute to the entry contract precisely when
    the equations fix the component to a copyable value. -/
def grounded (env : TypeEnv) (f : Forest) (edges : List Edge) (i : Var) :=
  ∃ ty, valueAnchor env ty = true ∧ forced f edges i ty

def active (env : TypeEnv) (f : Forest) (edges : List Edge) (σ : Assignment) :=
  ∀ p ∈ edges, grounded env f edges p.1 → agrees σ p

def selected (env : TypeEnv) (f : Forest) (edges : List Edge) (σ : Assignment) :=
  Fits f.nodes σ ∧ active env f edges σ

theorem joint.selected (h : joint f xs σ) : selected env f xs σ := ⟨h.1, fun e mem _ => h.2 e mem⟩

theorem grounded_iff (eq : ∀ σ, joint f xs σ → σ i = σ j) :
    grounded env f xs i ↔ grounded env f xs j :=
  ⟨fun ⟨t, kind, all⟩ => ⟨t, kind, fun σ sat => (eq σ sat).symm.trans (all σ sat)⟩,
   fun ⟨t, kind, all⟩ => ⟨t, kind, fun σ sat => (eq σ sat).trans (all σ sat)⟩⟩

theorem grounded_edge (e : edge ∈ xs) : grounded env f xs edge.1 ↔ grounded env f xs edge.2 :=
  grounded_iff fun _ m => m.2 _ e

def enabled (env : TypeEnv) (trial : Forest) (e : Edge) :=
  ∃ t, observedType trial e.1 = some t ∧ valueAnchor env t = true ∧ observedType trial e.2 = some t

theorem enabled_iff (edges : List Edge) (h : Bounded f.nodes) (allocated : Scoped f.nodes.size edges)
    (compatible : ∃ σ, joint f edges σ) (mem : edge ∈ edges) :
    enabled env (replacementTypes f edges) edge ↔ grounded env f edges edge.1 := by
  simp only [enabled, trial_iff edges h allocated compatible]
  exact ⟨fun ⟨t, left, kind, _⟩ => ⟨t, kind, left⟩,
    fun ⟨t, kind, left⟩ => ⟨t, left, kind, fun σ sat => (sat.2 _ mem).symm.trans (left σ sat)⟩⟩

end ViveProofs.Inference.Discovery.Replacement
