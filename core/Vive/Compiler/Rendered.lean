-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Decisions
import Vive.Compiler.Optimization.Lowering
import Vive.Core.Native.ScalarC.Body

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
    (choices : List Optimization.Worker := []) (mode := Optimization.Assumptions.frame) :
    Result (Chain source optimized root symbol unit ImageOf mode) := do
  match h : source.findProc? root with
  | none => throw s!"missing source worker '{root}'"
  | some original =>
    let workers := Literals.scalarWorkers unit
    let graph := Literals.candidate optimized root symbol unit workers
    let attempt (g : Checked) (recovered : Decisions.Derived optimized root symbol unit g)
        (params : List Optimization.Worker) : Result (Chain source optimized root symbol unit ImageOf mode) := do
      let target ← (Typing.reconstruct g root (CallFrame.infer g)).mapError (·.reason)
      let image ← inspect target.graph target.notes
      let optimization ← (Optimization.validate source target.graph root (choices := params) (mode := mode)).mapError (·.reason)
      return ⟨original,h,g,recovered,target,optimization,image⟩
    let initial := attempt graph (.inl rfl) choices
    match initial with
    | .ok _ => initial
    | .error _ =>
      match eq : Decisions.propose graph root symbol unit workers with
      | some folded => attempt folded (.inr eq) (Decisions.arguments optimized root choices)
      | none => initial

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit)
    (choices : List Optimization.Worker := []) :
    Result (Chain source optimized root symbol unit) :=
  composeWith source optimized root symbol unit (fun p _ => Native.ScalarC.inspectBody p root symbol unit) choices

/-- Capture one rendering to share its text between validators. -/
structure Emitted (l : Native.Lowering) where
  unit : C.TranslationUnit
  issued : l.render = .ok unit

def Emitted.read (l : Native.Lowering) : Result (Emitted l) :=
  match h : l.render with
  | .error why => .error why
  | .ok u => .ok ⟨u,h⟩

structure Issued (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  chain : Chain source l.graph root (l.toModule.symbol root) unit

inductive Certificate (source : Checked) (l : Native.Lowering) (root : String) where
  | direct (same : Native.ScalarC.Verified source l root)
  | optimized (checked : Issued source l root)

/-- Prefer the direct proof, which also preserves instruction fuel.
    Use optimizer correspondence for a changed sequence of blocks. -/
def verify (source : Checked) (l : Native.Lowering) (root : String) (product := Emitted.read l) :
    Result (Certificate source l root) := do
  let ⟨u,h⟩ ← product
  let symbol := l.toModule.symbol root
  if let .ok image := Native.ScalarC.inspectUnit source root symbol u then
    if let .ok proof := (Native.ScalarC.Issued.mk u h image).verify then return .direct proof
  return .optimized ⟨u,h,← compose source l.graph root symbol u (Optimization.choices l)⟩

end Vive.Compiler.Rendered
