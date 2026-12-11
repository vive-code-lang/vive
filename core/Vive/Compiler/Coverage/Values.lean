-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Products
import Vive.Compiler.Coverage.Tuple
import Vive.Compiler.Correspondence.Lexical.Link
import Vive.Compiler.ValueABI
import Vive.Compiler.ValueABI.Rendered
import Vive.Compiler.ValueABI.Results.Sources

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open ValueABI (Signature)

private def valuePreflight (graph : Checked) (q : CheckedProc) (layout : Signature env fn)
    (prepared : Result Native.Lowering) : Value := Id.run do
  let name := q.decl.name
  match prepared.bind (·.graph.procedure name) with
  | .error e => return unsupported graph name none e
  | .ok worker =>
    match ValueABI.check layout q worker with
    | .error why => return unsupported graph name why.pc why.reason
    | .ok certificate =>
      return counted (proved ["Vive.Compiler.ValueABI.Validation.inspects", "Vive.Compiler.ValueABI.Shape.plan_iff",
        "Vive.Compiler.ValueABI.Preflight.valid_call", "Vive.Compiler.ValueABI.Preflight.invalid_call"]
        ["The selected and lowered workers check the same incoming words in declaration order",
         "Each active leaf must fit its signed or unsigned domain, including Bool. Each variant has a valid tag and zero unused payload words",
         "Valid inputs reach the continuation. Malformed inputs refuse with unchanged memory and public slots"]
        ["The retained Surface declaration and flat incoming word frame. The theorem covers every tuple of words",
         "Reference execution of the native worker graph. C rendering and the caller's physical ABI remain trusted"])
        [("inputWords",encode layout.inputs.width),("resultWords",encode layout.output.width),
         ("referenceContinuation",encode certificate.reference.continuation.pc),
         ("loweredContinuation",encode certificate.lowered.continuation.pc)]

private def valueResults (graph : Checked) (name : String) (layout : Signature env fn)
    (checked : ValueABI.Verdict (ValueABI.Results.Witness graph name layout)) : Value :=
  match checked with
  | .error why => unsupported graph name why.pc why.reason
  | .ok _ =>
    counted (proved ["Vive.Compiler.ValueABI.Results.Witness.returns","Vive.Compiler.ValueABI.Encoding.serialize"]
      ["Every successful return contains the full canonical encoding of a value of the declared result type",
       "The active constructor determines the domains of its signed, unsigned and boolean leaves. Every unused payload word is zero",
       "Each helper contract used by the result proof has been checked against the selected callee and the caller's actual arguments"]
      ["The retained value signature and the selected Reference graph with its ordinary ordered word frame",
       "The conclusion holds whenever Reference returns success, for every choice of initial words, memory, policy and instruction budget"])
      [("inputWords",encode layout.inputs.width),("resultWords",encode layout.output.width)]

/-- Share the nominal layout and result witness between graph and C transport checks. -/
def valueReports (catalog : Correspondence.Catalog) (graph : Checked) (name : String)
    (types : Typing.CheckResult graph name) (units : Products) (named : Correspondence.Selection.Names := [])
    (packet := Correspondence.Lexical.packetCheck catalog graph named name) : List (String × Value) := Id.run do
  let some q := graph.findProc? name | return []
  if q.decl.isPrivate || !q.decl.args.all (fun a => a.ty == .word) then return []
  let .ok (some (.value s)) := catalog name | return []
  if s.adapter?.isSome then return []
  let .ok layout := ValueABI.signature s.types s.fn | return []
  let checked := ValueABI.Results.read graph name layout (ValueABI.Results.fromCatalog catalog)
  return [("valuePreflight",valuePreflight graph q layout units.lowering.get),
    ("valueResults",valueResults graph name layout checked),
    ("renderedValue",tupleReport graph name layout types units.lowering.get units.external checked.isOk packet.get.isOk)]

end Vive.Compiler.Coverage
