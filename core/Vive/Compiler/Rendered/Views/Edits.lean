-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views
import Vive.C.Views.Public.Edits
import Vive.Core.HostEntry.Carrier

namespace Vive.Core.Native.ViewC.Edits
open Vive.C.Views

def plainWord : Block → Bool
  | .ret _ | .jump _ | .branch .. | .assign .. | .call ..
  | .calculation (.guarded _) | .calculation (.division _) => true
  | _ => false

def wordCalls (texts : List String) :=
  ((Program.sections texts).filterMap Parser.callable).all fun f =>
    f.worker.blocks.all (plainWord ∘ Prod.snd)

def untouched (w : Worker) (slot : Nat) :=
  w.blocks.all (fun (_,b) => !Loans.touched w.vars b slot)

end Vive.Core.Native.ViewC.Edits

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

def snapshots (e : Edits) (d : C.Views.Program.Definition texts symbol) :=
  let slots := e.captures
  slots.isEmpty || (d.func.forward.isNone && ViewC.Edits.wordCalls texts &&
    slots.all (ViewC.Edits.untouched d.worker))

structure Editor (source : Checked) (root symbol : String) (output : Result C.Export) where
  product : C.Export
  generated : output = .ok product
  text : String
  last : C.Views.Public.lastDefinition product.unit.definitions = some text
  header : Edits
  parsed : C.Views.Public.Parser.editWords text = some header
  named : header.call.name = symbol
  pointers : header.call.byValue = false
  checks : header.guarded
  body : Body source root header.call.target product.unit
  original : editing body.original header
  target : editing body.image.proc header
  arguments : body.image.definition.worker.params.map C.Views.Variable.mode = header.call.modes
  snapshots : snapshots header body.image.definition

def readEdits (source : Checked) (root symbol : String) (output : Result C.Export) (optimized : Candidate)
    (types := Typing.certify source root) : Result (Editor source root symbol output) := do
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
            let body ← readBody source root h.call.target product.unit optimized types
            if edits : editing body.original h ∧ editing body.image.proc h ∧
                body.image.definition.worker.params.map C.Views.Variable.mode = h.call.modes then
              if same : snapshots h body.image.definition then
                return ⟨product,rfl,text,last,h,parsed,form.1,form.2,guards,body,edits.1,edits.2.1,edits.2.2,same⟩
              throw "cannot establish that a captured word stays unchanged"
            throw "input or result slots differ from the source or worker"
          throw "incomplete or excessive word and view range tests"
        throw "different public pointer entry"

end Vive.Compiler.Rendered.Views
