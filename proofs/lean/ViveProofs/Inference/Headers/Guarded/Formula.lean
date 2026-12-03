-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Equations
import ViveProofs.Inference.Discovery.Projection

/-! Guarded nominal equations over declaration positions.
    A projection imposes an equation once every assignment
    gives the receiver the same type. A set of solutions grows
    by union with any other set satisfying the same equations. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

abbrev Population := Family → Prop

def Forces (p : Population) (a : Address) (ty : Ty) := ∀ ρ, p ρ → ρ a = ty

def Matches (a : Option Address) (ρ : Family) (t : Ty) := ∀ pos, a = some pos → ρ pos = t

inductive Equation where
  | empty
  | all (fact : Family → Prop)
  | both (x y : Equation)
  | operands (size : Nat) (xs : Nat → Equation)
  | connects (a : Address) (expected : Option Address)
  | component (s : Schema) (op : Discovery.Projection) (receiver target : Address)

export Equation (empty all both operands connects component)

def Equation.holds (m : Population) : Equation → Prop
  | .empty => True
  | .all fact => ∀ ρ, m ρ → fact ρ
  | .both x y => x.holds m ∧ y.holds m
  | .operands n xs => ∀ i < n, (xs i).holds m
  | .connects a expected => ∀ ρ, m ρ → Matches expected ρ (ρ a)
  | .component s op src dst => ∀ ty, Forces m src ty → ∀ ρ, m ρ → Discovery.FromAnchor (op.select s.env ty) (ρ dst)

instance : CoeFun Equation (fun _ => Population → Prop) := ⟨fun eq p => eq.holds p⟩

def union (sets : Population → Prop) : Population := fun ρ => ∃ p, sets p ∧ p ρ

theorem Equation.join (e : Equation) (sets : Population → Prop) (each : ∀ p, sets p → e p) : e (union sets) := by
  induction e with
  | empty => exact True.intro
  | all _ => exact fun ρ ⟨p,ok,m⟩ => each p ok ρ m
  | both x y ih ik => exact ⟨ih fun p h => (each p h).1,ik fun p h => (each p h).2⟩
  | operands n xs ih => exact fun i b => ih i fun p h => each p h i b
  | connects _ _ => exact fun ρ ⟨p,ok,m⟩ => each p ok ρ m
  | component _ _ _ _ =>
    rintro ty forced ρ ⟨p,ok,m⟩
    exact each p ok ty (fun x sat => forced x ⟨p,ok,sat⟩) ρ m

abbrev Equations := Decl → Equation

structure Closed (s : Schema) (ds : Array Decl) (rules : Equations) (p : Population) : Prop where
  annotations : ∀ ρ, p ρ → Respects s.plans ρ
  bodies : ∀ d ∈ ds, rules d p

def Models (s : Schema) (ds : Array Decl) (rules : Equations) := union (Closed s ds rules)

def Compatible (s : Schema) (ds : Array Decl) (rules : Equations) := ∃ ρ, Models s ds rules ρ

def Determines (s : Schema) (ds : Array Decl) (rules : Equations) := Forces (Models s ds rules)

theorem closed (s : Schema) (ds : Array Decl) (rules : Equations) : Closed s ds rules (Models s ds rules) :=
  ⟨fun ρ ⟨_,h,m⟩ => h.annotations ρ m,fun d seen => (rules d).join _ (fun _ h => h.bodies d seen)⟩

theorem models_same (eq : ∀ d, d ∈ ds ↔ d ∈ es) : Models s ds rules = Models s es rules := by
  have each (p) : Closed s ds rules p ↔ Closed s es rules p :=
    ⟨fun h => ⟨h.annotations,fun d m => h.bodies d ((eq d).mpr m)⟩,
     fun h => ⟨h.annotations,fun d m => h.bodies d ((eq d).mp m)⟩⟩
  funext ρ
  exact propext (by simp only [Models,union,each])

end ViveProofs.Inference.Headers.Guarded
