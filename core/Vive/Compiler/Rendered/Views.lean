-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.ViewC.Group.Image

/-! Read the selected byte worker group from private or public C.
    A public entry also checks the caller's arguments and guards.
    The typed graph is the original selection or a validated
    optimization of it. -/
namespace Vive.Compiler.Rendered.Views
open Core Native

abbrev byValue (r : Request) := r.options.valueRoots.contains r.symbol

structure Emission (r : Request) (source : Checked) (root : String) (output : Result C.Export) where
  product : Vive.C.Export
  generated : output = .ok product
  original : CheckedProc
  selected : source.findProc? root = some original
  header : Native.ViewC.Public original r.symbol (byValue r) product

def emission (r : Request) (source : Checked) (root : String) (output : Result C.Export) : Result (Emission r source root output) := do
  match selected : source.findProc? root with
  | none => throw "missing public declaration"
  | some q =>
    match output with
    | .error why => throw why
    | .ok product => return ⟨product,rfl,q,selected,← Native.ViewC.inspect q r.symbol (byValue r) product⟩

/-- The private definition is checked independently of public pointer
    admission. Public calls reuse this body at the parsed target. -/
structure Body (source : Checked) (name symbol : String) (unit : C.TranslationUnit) where
  original : CheckedProc
  selected : source.findProc? name = some original
  graph : Checked
  path : Path source name graph
  typed : ∃ notes, Core.Typing.WellTyped graph name notes
  fields : ViewC.Group.Fields graph name
  image : ViewC.Group.Image graph name symbol unit fields

def readBody (source : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (optimized : Candidate) (types := Typing.certify source name) : Result (Body source name symbol unit) := do
  let workers := C.Views.Program.index unit.definitions
  let reader := fun g (_ : Core.Typing.Notes) => ViewC.Group.readGroup g name symbol unit workers
  if let .ok t := types then
    if let .ok ⟨cfg,im⟩ := reader source t.val then
      return ⟨im.proc,im.found,source,.direct,⟨_,t.property⟩,cfg,im⟩
  let _ ← ViewC.Group.definition workers (name,symbol)
  let chain ← composeWith source (← optimized.graph.get) name symbol unit reader optimized.choices.get (views := .pure workers)
  return ⟨chain.original,chain.selected,_,.optimized chain.optimization,
    ⟨_,chain.target.checked.typed⟩,chain.image.1,chain.image.2⟩

structure Artifact (r : Request) (source : Checked) (name : String) (output : Result C.Export)
    extends Emission r source name output, Body source name header.wrapper.target product.unit where
  arguments : image.definition.worker.params.map C.Views.Variable.mode = header.wrapper.modes
  layout : ViewC.shape image.proc = some (header.wrapper.inputs.map C.Views.Mode.kind,header.wrapper.outputs.length)
  errors : header.wrapper.errors = image.proc.decl.errorSlots header.wrapper.byValue

def inspect (e : Emission req source root output) (optimized : Candidate)
    (types := Typing.certify source root) : Result (Artifact req source root output) := do
  let b ← readBody source root e.header.wrapper.target e.product.unit optimized types
  let im := b.image
  if passed : im.definition.worker.params.map C.Views.Variable.mode = e.header.wrapper.modes then
    if shape : ViewC.shape im.proc = some (e.header.wrapper.inputs.map C.Views.Mode.kind,e.header.wrapper.outputs.length)
        ∧ e.header.wrapper.errors = im.proc.decl.errorSlots e.header.wrapper.byValue
    then return ⟨e,b.graph,b.path,b.typed,b.fields,im,passed,shape.1,shape.2⟩
    else throw "different source and worker signatures"
  else throw "different C argument passing modes"

end Vive.Compiler.Rendered.Views
