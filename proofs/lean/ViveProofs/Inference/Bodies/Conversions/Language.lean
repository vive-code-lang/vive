-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Generation
import ViveProofs.Inference.Bodies.Term

/-! A resolved call head denotes either a monomorphic
    procedure or a particular numeric domain. The
    lexical reader shares its selection with discovery. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Targets := Token → Option Ty
abbrev Spec := String → Policy World Ty

structure Heads where
  allowed : Token → Prop
  target : Targets

def Heads.procedure (h : Heads) (n : Token) := h.allowed n ∧ h.target n = none

def Selectable (q : Problem) (n : Token) (ty : Ty) := Calls.Named (scope q) n (.conversion ty) ∧ Ordinary q.env ty

structure Input (heads : Heads) (q : Problem) : Prop where
  base : Context heads.procedure q
  convert : ∀ n ty, heads.allowed n → heads.target n = some ty → Selectable q n ty

theorem Moves.scope (h : Moves q z cs phase) : Bodies.scope z = Bodies.scope q := by
  have e := h.same.env
  have a := h.same.binder
  have t := h.same.templates
  have s := h.same.signatures
  change z.env = q.env at e
  change z.binder? = q.binder? at a
  change z.templates = q.templates at t
  change z.signatures = q.signatures at s
  simp [Bodies.scope,e,a,t,s]

theorem Input.after (h : Input heads q) (r : Moves q z cs phase) : Input heads z := by
  refine ⟨r.context h.base,?_⟩
  simpa only [Selectable,r.scope,r.env] using h.convert

theorem Input.ready (h : Input heads q) : Ready q := h.base.ready
theorem Input.captures (h : Input heads q) : Captures q.store.size (world q) := h.base.captures

def Free (heads : Heads) (act : Solve Var) (r : Spec) :=
  ∀ q, Input heads q → Describes variableRead q (world q) (r q.path) (act q)

def ValueOnly (e : Expr) := (e matches .field .. | .index ..) = false

theorem direct (h : Term allowed e) : ValueOnly e := by cases h <;> rfl

end ViveProofs.Inference.Bodies.Conversions
