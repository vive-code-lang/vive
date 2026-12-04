-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Value
import ViveProofs.Inference.Bodies.Declarations.Formal

/-! Private discovery uses the type equations of a binding and
    leaves label freshness, annotation validity and operand
    restrictions to the body judgment. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

def Shared (allowed : Token → Prop) : Stmt → Prop
  | .bind _ _ e | .ret _ (some e) => Term allowed e
  | _ => False

def Script (allowed : Token → Prop) (xs : List Stmt) := ∀ a ∈ xs, Shared allowed a

theorem annotated {lang : Discovery.Language} (h : Blocks.Accepts lang.calls.env b ann ty) :
    Discovery.FromAnchor (Discovery.annotation lang ann) ty := by
  intro a found
  obtain ⟨token,some_,rfl⟩ := Option.map_eq_some.mp found
  exact (h token some_).2

theorem accept {lang : Discovery.Language} (old : Blocks.Accepts lang.calls.env b ann t)
    (new_ : Discovery.FromAnchor (Discovery.annotation lang ann) ty) : Blocks.Accepts lang.calls.env b ann ty := by
  intro token found
  exact ⟨(old token found).1,new_ _ (by simp [Discovery.annotation,found])⟩

theorem erase_step (h : Blocks.Step c w a stop z ds) (config : c.env = lang.calls.env)
    (shape : Shared allowed a) (map : Resolves allowed hs w) :
    z.procedures = w.procedures ∧ Discovery.Step lang hs c.result w.locals a z.locals := by
  cases h with
  | ret val => exact ⟨rfl,.ret ((value shape map).mp ⟨_,val⟩)⟩
  | binding val note fresh_ =>
    rw [install_locals]
    exact ⟨rfl,.bind ((value shape map).mp ⟨_,val⟩) (annotated (config ▸ note))⟩

structure Corresponds (base start finish : World) (names : Names) : Prop where
  keys : SameKeys base finish
  procedures : finish.procedures = start.procedures
  locals : finish.locals = names

theorem Corresponds.next (first : Corresponds x v u Γ) (later : Corresponds z u last ns) :
    Corresponds z v last ns := ⟨later.keys,later.procedures.trans first.procedures,later.locals⟩

theorem restore_step (h : Blocks.Step c w a stop z ds) (config : c.env = lang.calls.env)
    (shape : Shared allowed a) (same : SameKeys w v) (map : Resolves allowed hs v)
    (model : Discovery.Step lang hs ty v.locals a ns) :
    ∃ u uses, Blocks.Step {c with result := ty} v a stop u uses ∧ Corresponds z v u ns := by
  cases h with
  | ret =>
    cases model with
    | ret m =>
      obtain ⟨_,t⟩ := (value (path := c.path) shape map).mpr m
      exact ⟨_,_,.ret t,same,rfl,rfl⟩
  | binding old note fresh_ =>
    cases model with
    | bind m eq =>
      obtain ⟨_,t⟩ := (value (path := c.path) shape map).mpr m
      have val := accept (config ▸ note) eq
      rw [←config] at val
      exact ⟨_,_,.binding t val (by rw [same.1]; exact fresh_),same.install ..,rfl,install_locals ..⟩

end ViveProofs.Inference.Bodies.Declarations
