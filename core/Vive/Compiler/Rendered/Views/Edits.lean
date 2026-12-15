-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views
import Vive.C.Views.Public.Edits
import Vive.Core.HostEntry.Carrier

namespace Vive.Compiler.Rendered.Views
open Core Native
open C.Views.Public (Edits)

def editSlots (q : Proc) := q.args.zipIdx.filterMap fun (s,i) => if s.hostEdit then some i else none

def transfers (q : CheckedProc) (e : Edits) :=
  e.sources = [] ∨ e.slots = [] ∧ e.call.outputs = [] ∧
    e.sources = (q.decl.hostResults []).yes.map Prod.snd ∧ ∀ i ∈ e.sources,
      q.decl.args[i]?.any fun s => s.live && s.ty == .word && q.decl.liveOnExit true s

instance : Decidable (transfers q e) := by unfold transfers; infer_instance

def editing (q : CheckedProc) (e : Edits) :=
  ViewC.shape q = some (e.call.inputs.map C.Views.Mode.kind,e.call.outputs.length) ∧
  editSlots q.decl = e.slots ∧ transfers q e ∧ ∀ i ∈ e.slots, (q.decl.args[i]?).any fun s =>
    s.ty == .word && q.decl.liveOnExit true s && q.decl.liveOnExit false s

instance : Decidable (editing q e) := by unfold editing; infer_instance

structure EditHeader (symbol : String) (output : Result C.Export) where
  product : C.Export
  generated : output = .ok product
  text : String
  last : C.Views.Public.lastDefinition product.unit.definitions = some text
  header : Edits
  parsed : C.Views.Public.Parser.editWords text = some header
  named : header.call.name = symbol
  pointers : header.call.byValue = false
  checks : header.guarded

def editHeader (symbol : String) (output : Result C.Export) : Result (EditHeader symbol output) := do
  match output with
  | .error why => throw why
  | .ok product =>
    match last : C.Views.Public.lastDefinition product.unit.definitions with
    | none => throw "missing public definition"
    | some text =>
      match parsed : C.Views.Public.Parser.editWords text with
      | none => throw "expected pointers for edited or returned inputs"
      | some h =>
        if form : h.call.name = symbol ∧ h.call.byValue = false then
          if guards : h.guarded then
            return ⟨product,rfl,text,last,h,parsed,form.1,form.2,guards⟩
          throw "incomplete or excessive word and view range tests"
        throw "different public pointer entry"

structure Editor (source : Checked) (root symbol : String) (output : Result C.Export)
    extends EditHeader symbol output where
  body : Body source root header.call.target product.unit
  original : editing body.original header
  target : editing body.image.proc header
  unbounded : ObjectC.inputBounds body.original.decl = []
  arguments : body.image.definition.worker.params.map C.Views.Variable.mode = header.call.modes
  retains : Transfers.Retention body.graph (header.captures.map (root,·))

def readEdits (source : Checked) (root : String) (e : EditHeader symbol output) (optimized : Candidate)
    (types := Typing.certify source root) : Result (Editor source root symbol output) := do
  let h := e.header
  let body ← readBody source root h.call.target e.product.unit optimized types
  if edits : ObjectC.inputBounds body.original.decl = [] ∧ editing body.original h ∧ editing body.image.proc h ∧
      body.image.definition.worker.params.map C.Views.Variable.mode = h.call.modes then
    let retained ← Transfers.Retention.inspect body.graph (h.captures.map (root,·))
    return ⟨e,body,edits.2.1,edits.2.2.1,edits.1,edits.2.2.2,retained⟩
  throw "input or result slots differ from the source or worker"

end Vive.Compiler.Rendered.Views
