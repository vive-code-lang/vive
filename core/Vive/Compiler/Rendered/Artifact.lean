-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Chain
import Vive.Core.Native.ScalarC.Export

/-! Match the public wrapper and its worker in a supplied C export.
    Check the source graph directly or validate its correspondence
    with a typed reconstruction of the optimized graph. -/
namespace Vive.Compiler.Rendered
open Core Native.ScalarC

/-- The candidate graph and its call contexts stay deferred
    when the direct check succeeds. -/
structure Candidate where
  graph : Thunk (Result Checked)
  choices : Thunk (List Optimization.Worker)

inductive Path (source : Checked) (root : String) : Checked → (mode : Optimization.Assumptions := .frame) → Type where
  | direct : Path source root source mode
  | optimized (proof : Optimization.Certificate source target root mode) : Path source root target mode

def Path.isDirect : Path source root target mode → Bool
  | .direct => true
  | .optimized _ => false

/-- A checked path from the selected source to the worker called by the supplied wrapper. -/
structure Artifact (source : Checked) (root : String) (output : Result C.Export) (family : BodyFamily := Bodies)
    (mode : Optimization.Assumptions := .frame) where
  product : C.Export
  emitted : output = .ok product
  original : CheckedProc
  found : source.findProc? root = some original
  scalars : ¬original.decl.args.any Slot.hostEdit
  target : Checked
  path : Path source root target mode
  call : PublicImage target root product family
  typed : ∃ notes, Typing.WellTyped target root notes

abbrev Inspector (family : BodyFamily) (name : String) :=
  ∀ (p : Checked) (sym : String) (u : C.TranslationUnit) (n : Typing.Notes),
    Result (Typing.WellTyped p name n → Image p name sym u (family p name sym u))

abbrev Layout (family : BodyFamily) :=
  ∀ {p name sym u q w}, family p name sym u q w → Workers.Signature q w

/-- Read the complete definitions. If the input graph does not already
    describe the C worker, try the graph after optimization. -/
def readArtifactWith (source : Checked) (root : String) (output : Result C.Export)
    (optimized : Thunk (Result Checked)) (reader : Inspector family root) (layout : Layout family)
    (types := Typing.certify source root) (choices : Thunk (List Optimization.Worker) := Thunk.pure [])
    (mode := Optimization.Assumptions.frame) : Result (Artifact source root output family mode) := do
  match output with
  | .error why => throw why
  | .ok product =>
    let w ← wrapper product
    let inspect := fun graph n => reader graph w.adapter.target product.unit n
    if let .ok t := types then
      if let .ok direct := inspect source t.val then
        let img := direct t.property
        let call ← w.attachWith img (layout img.certificate)
        return ⟨product,rfl,call.image.proc,call.image.selected,call.shape.scalars,source,.direct,call,t.val,t.property⟩
    let chain ← composeWith source (← optimized.get) root w.adapter.target product.unit inspect choices.get mode
    let img := chain.image chain.target.checked.typed
    let call ← w.attachWith img (layout img.certificate)
    let scalars ← valueInputs chain.original.decl
    return ⟨product,rfl,chain.original,chain.selected,scalars.down,chain.target.graph,.optimized chain.optimization,
      call,_,chain.target.checked.typed⟩

def readArtifact (source : Checked) (root : String) (output : Result C.Export)
    (optimized : Thunk (Result Checked)) (types := Typing.certify source root)
    (choices : Thunk (List Optimization.Worker) := Thunk.pure []) (mode := Groups.Mode.single) :
    Result (Artifact source root output mode.family) :=
  readArtifactWith source root output optimized (mode.read · root) Bodies.signature types choices

end Vive.Compiler.Rendered
