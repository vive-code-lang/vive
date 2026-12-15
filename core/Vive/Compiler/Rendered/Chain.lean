-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization
import Vive.Compiler.Rendered.Decisions
import Vive.Compiler.Rendered.Groups.Mode
import Vive.Core.Typing

/-!
# Matching a source worker to optimized C text

The optimizer changes which private slots are definitely initialized.
Reconstruct the typing masks on its result, validate the source against
that graph, and check the complete rendered definition against the same
graph. The reconstructed graph is used only as a proof intermediate.
-/

namespace Vive.Compiler.Rendered
open Core

structure Chain (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (ImageOf : Checked → Typing.Notes → Type := fun p _ => Native.ScalarC.BodyImage p root symbol unit)
    (mode : Optimization.Assumptions := .frame) where
  original : CheckedProc
  selected : source.findProc? root = some original
  proposal : Checked
  recovered : Decisions.Derived optimized root symbol unit proposal
  target : Typing.Reconstruction proposal root (CallFrame.infer proposal)
  optimization : Optimization.Certificate source target.graph root mode
  image : ImageOf target.graph target.notes

def composeWith (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    {ImageOf : Checked → Typing.Notes → Type} (inspect : ∀ p notes, Result (ImageOf p notes))
    (choices : List Optimization.Worker := []) (mode := Optimization.Assumptions.frame)
    (views := Literals.viewWorkers unit) (objects := Literals.objectWorkers unit) :
    Result (Chain source optimized root symbol unit ImageOf mode) := do
  match h : source.findProc? root with
  | none => throw s!"missing source worker '{root}'"
  | some original =>
    let workers := Literals.scalarWorkers unit
    let graph := Literals.candidate optimized root symbol unit workers views objects
    have same : Literals.candidate optimized root symbol unit = graph :=
      congr (congrArg (@Literals.candidate optimized root symbol unit workers) (Literals.sameIndex _ views))
        (Literals.sameIndex _ objects)
    let attempt (g : Checked) (recovered : Decisions.Derived optimized root symbol unit g)
        (params : List Optimization.Worker) : Result (Chain source optimized root symbol unit ImageOf mode) := do
      let target ← (Typing.reconstruct g root (CallFrame.infer g)).mapError (·.reason)
      let image ← inspect target.graph target.notes
      let optimization ← (Optimization.validate source target.graph root (choices := params) (mode := mode)).mapError (·.reason)
      return ⟨original,h,g,recovered,target,optimization,image⟩
    let initial := attempt graph (.inl same) choices
    match initial with
    | .ok _ => initial
    | .error _ =>
      match eq : Decisions.propose graph root symbol unit workers with
      | some folded => attempt folded (.inr (by rw [same]; exact eq)) (Decisions.arguments optimized root choices)
      | none => initial

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (choices : List Optimization.Worker := []) :
    Result (Chain source optimized root symbol unit) :=
  composeWith source optimized root symbol unit (fun p _ => Native.ScalarC.inspectBody p root symbol unit) choices

namespace Groups
open Native.ScalarC

abbrev Chain (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) (mode : Mode := .single) :=
  Rendered.Chain source optimized root symbol unit (fun p notes => Group.Image p root symbol unit notes mode.rules)

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) (mode : Mode := .single)
    (choices : List Optimization.Worker := []) :
    Result (Chain source optimized root symbol unit mode) :=
  composeWith source optimized root symbol unit (fun p notes => mode.inspect p root symbol unit notes) choices

end Groups
end Vive.Compiler.Rendered
