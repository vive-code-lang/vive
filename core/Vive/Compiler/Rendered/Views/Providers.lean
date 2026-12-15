-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views
import Vive.Core.Native.ViewC.Providers.Protocol

/-! Connect the parsed public wrapper to the typed worker group
    with matched provider stages in the emitted unit. -/
namespace Vive.Compiler.Rendered.Views.Providers
open Core Native
open C.Views.Foreign (Protocol)
open ViewC.Providers (Covered)

abbrev Chain (source tgt : Checked) (root symbol : String) (unit : C.TranslationUnit) (v : Protocol := .words) :=
  Rendered.Chain source tgt root symbol unit (fun g _ => ViewC.Providers.Workers v source g root symbol unit) .byValue

structure Artifact (r : Request) (src tgt : Checked) (root : String) (action : Result C.Export) (v : Protocol := .words)
    extends Emission r src root action where
  covered : Covered v src
  chain : Chain src tgt root header.wrapper.target product.unit v
  modes : chain.image.definition.worker.params.map C.Views.Variable.mode = header.wrapper.modes
  shape : ViewC.shape chain.image.proc = some (header.wrapper.inputs.map C.Views.Mode.kind,header.wrapper.outputs.length)
  errors : header.wrapper.errors = chain.image.proc.decl.errorSlots header.wrapper.byValue

def read (r : Request) (src tgt : Checked) (root : String) (action : Result C.Export)
    (choices : List Optimization.Worker := []) (v : Protocol := .words) : Result (Artifact r src tgt root action v) := do
  let e ← emission r src root action
  if covered : Covered v src then
    let u := e.product.unit
    let w := e.header.wrapper
    -- Each proposed graph must describe the same parsed workers.
    let workers := C.Views.Program.index u.definitions
    let _ ← ViewC.Group.definition workers (root,w.target)
    let inspect := fun g (_ : Core.Typing.Notes) => ViewC.Providers.read v src g root w.target u workers
    let c ← composeWith src tgt root w.target u inspect choices .byValue (.pure workers)
    if ok : c.image.definition.worker.params.map C.Views.Variable.mode = w.modes ∧
        ViewC.shape c.image.proc = some (w.inputs.map C.Views.Mode.kind,w.outputs.length) ∧
        w.errors = c.image.proc.decl.errorSlots w.byValue then
      return ⟨e,covered,c,ok.1,ok.2.1,ok.2.2⟩
    throw "different public and worker signatures"
  throw "inconsistent source provider declarations"

end Vive.Compiler.Rendered.Views.Providers
