-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Transfer

/-! Private type equations with nominal projections. An ordinary
    equation must hold in every assignment. A conditional clause
    supplies its component equation once every remaining assignment
    gives the receiver the same type. The clauses refer only to assignments
    of the original signature slots. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

def Implies (p q : Meaning) := ∀ σ, p σ → q σ
def Forced (models : Meaning) (v : Var) (t : Ty) := ∀ σ, models σ → σ v = t
def ExistsModel (p : Meaning) := ∃ σ, p σ

inductive Clause where
  | fact (assertion : Meaning)
  | read (slot : Var) (consequence : Ty → Meaning)

abbrev Clauses := List Clause
abbrev Rules := Decl → Clauses

def Clause.holds (models : Meaning) : Clause → Prop
  | .fact p => Implies models p
  | .read i p => ∀ t, Forced models i t → Implies models (p t)

def Holds (models : Meaning) (rs : Clauses) := ∀ r ∈ rs, Clause.holds models r

def Satisfies (models : Meaning) (ds : Array Decl) (rules : Rules) := ∀ d ∈ ds, Holds models (rules d)

structure Closed (base : Meaning) (ds : Array Decl) (rules : Rules) (models : Meaning) : Prop where
  initial : Implies models base
  all : Satisfies models ds rules

/-- Union of the closed sets of assignments. A receiver has a
    determined nominal type only when every such set forces it. -/
def Solutions (base : Meaning) (ds : Array Decl) (rules : Rules) (σ : Assignment) :=
  ∃ p, Closed base ds rules p ∧ p σ

theorem Closed.included (h : Closed base ds rules p) : Implies p (Solutions base ds rules) :=
  fun _ m => ⟨p,h,m⟩

theorem Forced.restrict (one : Forced p i t) (sub : Implies q p) : Forced q i t :=
  fun σ hit => one σ (sub σ hit)

theorem closed (base : Meaning) (ds : Array Decl) (rules : Rules) :
    Closed base ds rules (Solutions base ds rules) := by
  refine ⟨fun σ ⟨_,part,hit⟩ => part.initial σ hit,?_⟩
  intro d mem c seen
  cases c with
  | fact a =>
    rintro σ ⟨p,ok,m⟩
    exact ok.all d mem _ seen σ m
  | read i effect =>
    rintro t has σ ⟨p,ok,m⟩
    exact ok.all d mem _ seen t (has.restrict ok.included) σ m

theorem same (sources : ∀ d, d ∈ ds ↔ d ∈ es) : Solutions base ds rules = Solutions base es rules := by
  have go : ∀ p, Closed base ds rules p ↔ Closed base es rules p := by
    intro p
    have eq : Satisfies p ds rules ↔ Satisfies p es rules := by simp only [Satisfies,sources]
    exact ⟨fun h => ⟨h.initial,eq.mp h.all⟩,fun h => ⟨h.initial,eq.mpr h.all⟩⟩
  funext σ
  exact propext (by simp only [Solutions,go])

def Clause.scoped (n : Nat) : Clause → Prop
  | .fact p => Captures n p
  | .read i k => i < n ∧ ∀ t, Captures n (k t)

def Scoped (n : Nat) (rs : Clauses) := ∀ c ∈ rs, Clause.scoped n c

theorem holds_append : Holds p (xs ++ ys) ↔ Holds p xs ∧ Holds p ys := List.forall_mem_append

theorem scoped_append : Scoped n (xs ++ ys) ↔ Scoped n xs ∧ Scoped n ys := List.forall_mem_append

/-- Every solution of the ordinary equations and all possible
    projected equations witnesses a closed singleton. -/
def Clause.realized (σ : Assignment) : Clause → Prop
  | .fact p => p σ
  | .read i k => k (σ i) σ

theorem realized {p : Meaning} {rules : Rules} {ds : Array Decl} (base : p σ)
    (actual : ∀ d ∈ ds, ∀ c ∈ rules d, Clause.realized σ c) : Solutions p ds rules σ := by
  refine ⟨fun τ => τ = σ,⟨fun _ eq => eq.symm ▸ base,?_⟩,rfl⟩
  intro d mem c hit
  have info := actual d mem c hit
  cases c with
  | fact a => exact fun _ eq => eq.symm ▸ info
  | read i k =>
    intro t forced τ eq
    rw [eq,←forced σ rfl]
    exact info

end ViveProofs.Inference.Discovery.Conditional
