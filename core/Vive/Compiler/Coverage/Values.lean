-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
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

private def encoding (valid : Bool) :=
  if valid then ["The published result words form the canonical encoding of a value of the declared type"] else []

private def inputs := [
  "The public word wrapper and its called workers parse from the same emitted translation unit",
  "Every malformed nominal input, including an unknown tag or nonzero padding, refuses for all sufficient worker budgets",
  "For multiple result pointers the wrapper checks each eight-byte extent and rejects every overlap before calling the worker",
  "Success delivers all initialized result words in order. Refusal preserves every caller cell"]

private def assumes := [
  "The default external C export with pointer results and the retained Surface value declaration",
  "Live writable caller objects, disjoint automatic storage, 64-bit byte addresses and the modeled range helpers",
  "32-bit C int, exact-width two’s-complement types, signed __int128, arithmetic signed right shift and GCC/Clang overflow builtins",
  "The C toolchain implements the modeled operations, headers, macros and function attributes"]

private def matched := ["ViveProofs.ABI.Tuple.definitions","ViveProofs.ABI.Tuple.invalid_encoding",
  "ViveProofs.ABI.Tuple.invalid_destination","ViveProofs.ABI.Tuple.direct"]

private def describe {sig : Signature env fn} (call : ValueABI.Rendered.Call sig graph root style action)
    (comparison : String) (result : Value) :=
  let report := withField result "comparison" (encode comparison)
  let certificate := call.body.image.certificate
  counted report [("blocks",encode certificate.blockCount),("workers",encode certificate.workerCount),
    ("inputWords",encode sig.inputs.width),("resultWords",encode sig.output.width),
    ("destinationChecks",encode call.public_.adapter.ranges.length)]

private def renderGap (lowered : Checked) (root why : String) : Value := Id.run do
  if let some proc := lowered.findProc? root then
    if let some (pc,reason) := Native.ScalarC.Workers.outside? proc then
      return unsupported lowered root pc (reason ++ ". " ++ why)
  return unsupported lowered root none why

private def renderedValue (graph : Checked) (root : String) (layout : Signature env fn)
    (types : TypeProof graph root) (units : Products) (valid : Option (ValueABI.Results.Witness graph root layout))
    (packet : Option (Correspondence.Lexical.ProgramCertificate catalog graph named root .vector)) : Value :=
  let source := if packet.isSome then ["ViveProofs.ABI.Tuple.lexical_iff","ViveProofs.ABI.Tuple.continues_iff"] else []
  let semantics := if packet.isSome then
    ["The retained lexical value program and the complete public C function have exactly the same finite replies, including refusal",
     "If the source has no finite reply, the C call runs for every instruction budget"] else []
  match units.lowering.get with
  | .error why => unsupported graph root none why
  | .ok l =>
    match ValueABI.Rendered.verify layout graph l.graph root false units.external.get types with
    | .error why => renderGap l.graph root why
    | .ok (.direct call) =>
      let more := if valid.isSome then ["ViveProofs.ABI.Tuple.direct_encoding"] else []
      let evidence := proved (matched ++ more ++ source) (inputs ++ semantics ++ encoding valid.isSome ++
        ["At every worker budget, the selected Reference procedure and its public C call have the same status and result words"])
        assumes
      describe call "direct" evidence
    | .ok (.optimized code _) =>
      let more := if valid.isSome then ["ViveProofs.ABI.Tuple.optimized_encoding"] else []
      let evidence := proved (matched ++ ["ViveProofs.ABI.Tuple.source_to_c","ViveProofs.ABI.Tuple.c_to_source"] ++ more ++ source)
        (inputs ++ semantics ++ encoding valid.isSome ++ ["Terminating calls in the selected Reference graph and emitted C agree on status and every result word, allowing different budgets"])
        assumes
      describe code.call "optimized" evidence
    | .ok (.intermediate code why) =>
      let evidence := proved matched (inputs ++
        ["At every worker budget the public C call agrees with the typed reconstruction of the lowered graph"])
        assumes
      describe code.call "lowered" (withField (unsupported graph why.procedure why.pc why.reason) "established" evidence)

/-- Share the nominal layout and result witness between graph and C transport checks. -/
def valueReports (catalog : Correspondence.Catalog) (graph : Checked) (name : String)
    (types : TypeProof graph name) (units : Products) (named : Correspondence.Selection.Names := [])
    (packet := Correspondence.Lexical.packetCheck catalog graph named name) : List (String × Value) := Id.run do
  let some q := graph.findProc? name | return []
  if q.decl.isPrivate || !q.decl.args.all (fun a => a.ty == .word) then return []
  let .ok (some (.value s)) := catalog name | return []
  if s.adapter?.isSome then return []
  let .ok layout := ValueABI.signature s.types s.fn | return []
  let checked := ValueABI.Results.read graph name layout (ValueABI.Results.fromCatalog catalog)
  return [("valuePreflight",valuePreflight graph q layout units.lowering.get),
    ("valueResults",valueResults graph name layout checked),
    ("renderedValue",renderedValue graph name layout types units checked.toOption packet.get.toOption)]

end Vive.Compiler.Coverage
