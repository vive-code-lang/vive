-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Value
import ViveProofs.Inference.Bodies.Declarations.Formal

/-! Private discovery uses the type equations of a binding and
    leaves label freshness, annotation validity and operand
    restrictions to the body judgment. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Shared (allowed : Token → Prop) := Blocks.Shape allowed (fun _ => True) False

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

def Erases (allowed : Token → Prop) (a : Stmt) :=
  ∀ {c : Blocks.Config} {w stop z ds} {lang : Discovery.Language} {hs},
    Blocks.Step c w a stop z ds → c.env = lang.calls.env → Resolves allowed hs w →
    z.procedures = w.procedures ∧ Discovery.Step lang hs c.result w.locals a z.locals

structure Corresponds (base start finish : World) (names : Names) : Prop where
  keys : SameKeys base finish
  procedures : finish.procedures = start.procedures
  locals : finish.locals = names

theorem Corresponds.next (first : Corresponds x v u Γ) (later : Corresponds z u last ns) :
    Corresponds z v last ns := ⟨later.keys,later.procedures.trans first.procedures,later.locals⟩

def Restores (allowed : Token → Prop) (a : Stmt) :=
  ∀ {c : Blocks.Config} {w stop z ds} {lang : Discovery.Language} {hs ty v ns},
    Blocks.Step c w a stop z ds → c.env = lang.calls.env → SameKeys w v → Resolves allowed hs v →
    Discovery.Step lang hs ty v.locals a ns →
    ∃ u uses, Blocks.Step {c with result := ty} v a stop u uses ∧ Corresponds z v u ns

theorem SameKeys.inner (same : SameKeys w v) : SameKeys (Blocks.enterScope w) (Blocks.enterScope v) :=
  ⟨rfl,same.2⟩

theorem SameKeys.deeper (same : SameKeys w v) : SameKeys (Blocks.enterLoop w) (Blocks.enterLoop v) :=
  ⟨same.1,same.2.1,congrArg Nat.succ same.2.2⟩

theorem Resolves.inner (h : Resolves allowed hs w) : Resolves allowed hs (Blocks.enterScope w) := h
theorem Resolves.deeper (h : Resolves allowed hs w) : Resolves allowed hs (Blocks.enterLoop w) := h

end ViveProofs.Inference.Bodies.Declarations
