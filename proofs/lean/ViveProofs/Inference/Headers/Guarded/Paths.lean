-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Principal

/-! A written type, a scalar requirement or a selected
    component can anchor a chain of equalities. Following
    such paths proves inferability at eligible destinations
    and can establish grounding of the whole program. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

inductive Within (x : Equation) : Equation → Prop where
  | self : Within x x
  | left (h : Within x a) : Within x (both a b)
  | right (h : Within x b) : Within x (both a b)
  | operand (bound : i < n) (h : Within x (xs i)) : Within x (operands n xs)

theorem Within.implied (h : Within e φ) (sat : φ p) : e p := by
  induction h with
  | self => exact sat
  | left _ ih => exact ih sat.1
  | right _ ih => exact ih sat.2
  | operand b _ ih => exact ih (sat _ b)

def Mentioned (ds : Array Decl) (eqs : Equations) (e : Equation) := ∃ d ∈ ds, Within e (eqs d)

theorem Mentioned.holds (h : Mentioned ds eqs e) : e (Models s ds eqs) :=
  let ⟨d,hit,part⟩ := h
  part.implied ((closed s ds eqs).bodies d hit)

inductive Derived (s : Schema) (ds : Array Decl) (eqs : Equations) : Address → Ty → Prop where
  | written (ty : slot s.plans a = some (some t)) : Derived s ds eqs a t
  | fact (h : Mentioned ds eqs (all p)) (info : Forces p a t) : Derived s ds eqs a t
  | forward (edge : Mentioned ds eqs (connects a (some b))) (src : Derived s ds eqs a t) : Derived s ds eqs b t
  | backward (edge : Mentioned ds eqs (connects a (some b))) (dst : Derived s ds eqs b t) : Derived s ds eqs a t
  | project (edge : Mentioned ds eqs (component schema_ op a b)) (src : Derived s ds eqs a t)
      (select : op.select schema_.env t = some u) : Derived s ds eqs b u

theorem Derived.forces (h : Derived s ds eqs a t) : Determines s ds eqs a t := by
  induction h with
  | written hit => exact fun ρ m => (closed s ds eqs).annotations ρ m _ _ hit
  | fact hit info => exact fun ρ m => info ρ (hit.holds ρ m)
  | forward edge _ src => exact fun ρ m => (edge.holds ρ m _ rfl).trans (src ρ m)
  | backward edge _ dst => exact fun ρ m => (edge.holds ρ m _ rfl).symm.trans (dst ρ m)
  | project edge _ select src => exact fun ρ m => edge.holds _ src ρ m _ select

theorem Derived.installed (h : Derived s ds eqs a t) (run : Answers s ds eqs z)
    (hole : slot s.plans a = some none) (eligible : Allowed s ds a t) : readPosition z a = some t :=
  (run a t).mpr (.inr ⟨hole,eligible,h.forces⟩)

def Anchored (s : Schema) (ds : Array Decl) (eqs : Equations) :=
  ∀ env op a b, Mentioned ds eqs (component env op a b) → ∃ ty u, Derived s ds eqs a ty ∧ op.select env.env ty = some u

theorem Anchored.grounded (h : Anchored s ds eqs) : Grounded s ds eqs := by
  have go (e : Equation) (each : ∀ x, Within x e → Mentioned ds eqs x) : e.ready (Models s ds eqs) := by
    induction e with
    | empty | all | connects => exact True.intro
    | both _ _ a b => exact ⟨a fun x p => each x (.left p),b fun x p => each x (.right p)⟩
    | operands n es next => exact fun i pos => next i fun x p => each x (.operand pos p)
    | component k op a b =>
      obtain ⟨ty,t,path,valid⟩ := h k op a b (each _ .self)
      exact ⟨ty,t,path.forces,valid⟩
  exact fun d mem => go _ fun _ part => ⟨d,mem,part⟩

theorem Anchored.covered (h : Anchored s ds eqs) (syntax_ : Recognized s ds eqs) (ok : Compatible s ds eqs) :
    Covered s ds := ⟨eqs,syntax_,ok,h.grounded⟩

end ViveProofs.Inference.Headers.Guarded
