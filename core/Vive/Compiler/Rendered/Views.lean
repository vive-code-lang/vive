-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.ViewC.Group.Image

/-! Check the public byte wrapper and every worker it calls in
    an actual export. The typed graph comes from the original
    selection or a validated optimization of that selection. -/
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

structure Artifact (r : Request) (source : Checked) (name : String) (output : Result C.Export) extends Emission r source name output where
  graph : Checked
  path : Path source name graph
  typed : ∃ notes, Core.Typing.WellTyped graph name notes
  fields : ViewC.Group.Fields graph name
  image : ViewC.Group.Image graph name header.wrapper.target product.unit fields
  arguments : image.definition.worker.params.map C.Views.Variable.mode = header.wrapper.modes
  layout : ViewC.shape image.proc = some (header.wrapper.inputs.map C.Views.Mode.kind,header.wrapper.outputs.length)
  errors : header.wrapper.errors = image.proc.decl.errorSlots header.wrapper.byValue

private def attach {source graph : Checked} (e : Emission r source name output) (path : Path source name graph)
    (typed : ∃ notes, Core.Typing.WellTyped graph name notes)
    (pack : ViewC.Group.Package graph name e.header.wrapper.target e.product.unit) : Result (Artifact r source name output) :=
  let ⟨cfg,im⟩ := pack
  if passed : im.definition.worker.params.map C.Views.Variable.mode = e.header.wrapper.modes then
    if shape : ViewC.shape im.proc = some (e.header.wrapper.inputs.map C.Views.Mode.kind,e.header.wrapper.outputs.length)
        ∧ e.header.wrapper.errors = im.proc.decl.errorSlots e.header.wrapper.byValue
    then .ok ⟨e,graph,path,typed,cfg,im,passed,shape.1,shape.2⟩ else .error "different source and worker signatures"
  else .error "different C argument passing modes"

def inspect (e : Emission req source root output) (optimized : Candidate)
    (types := Typing.certify source root) : Result (Artifact req source root output) := do
  let sym := e.header.wrapper.target
  let unit := e.product.unit
  let reader := fun g (_ : Core.Typing.Notes) => ViewC.Group.readGroup g root sym unit
  if let .ok t := types then
    if let .ok im := reader source t.val then
      return ← attach e .direct ⟨_,t.property⟩ im
  let chain ← composeWith source (← optimized.graph.get) root sym unit reader optimized.choices.get
  attach e (.optimized chain.optimization) ⟨_,chain.target.checked.typed⟩ chain.image

end Vive.Compiler.Rendered.Views
