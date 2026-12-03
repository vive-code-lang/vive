-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
import Vive.Compiler.Rendered.Views
import Vive.Compiler.Correspondence.Lexical.Services.Verifier

/-! The declaration report checks one external byte-view export.
    Successful preflight remains visible when the worker proof
    stops at a subsequent instruction. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open Correspondence (Catalog)

private def preflight := ["ViveProofs.Renderer.Views.Emission.linked","ViveProofs.Renderer.Views.ABI.rejected"]
private def ranges := [
  "Admission checks every nonempty view and result address. Read-only views may overlap. Writable regions are disjoint from other regions",
  "A failed preflight returns refusal before entering the worker, preserving every caller byte"]
private def header := [
  "The default external export and a runtime header accepted by the range-helper reader",
  "64-bit flat byte addresses and size_t. The C toolchain implements the modeled operations, header macros and function attributes"]

private def describe (c : Rendered.Views.Artifact req graph name output)
    (lexical : Option (Correspondence.Lexical.Borrowed.Certificate program graph name name)) : Value :=
  let source := if lexical.isSome then ["ViveProofs.Renderer.Views.Document.lexical_iff"] else []
  let semantics := if lexical.isSome then
    ["The resolved lexical program and public C call admit exactly the same finite results, including all byte edits and every result word"]
    else []
  let report := proved (preflight ++ ["ViveProofs.Renderer.Views.ABI.source_iff","ViveProofs.Renderer.Views.ABI.refusal",
    "ViveProofs.Renderer.Views.ABI.Response.load","ViveProofs.Renderer.Views.ABI.defined"] ++ source)
    (ranges ++ [
      "Every finite call agrees with the selected Reference graph in both directions, including nested calls and checked windows",
      "The worker confines its edits to mutable input regions. Success publishes each result word in order. Refusal retains preceding edits and preserves the caller's result words",
      "On return every input view observes the worker's final bytes through its original allocation and offset"] ++ semantics)
    (header ++ [
      "Live backing for nonempty input views, correctly typed arguments and aligned writable uint64_t result objects",
      "Synchronous calls with separate automatic storage and sufficient stack space. Target byte order for result publication"])
  let mode := if c.path.isDirect then "direct" else "optimized"
  let w := c.header.wrapper
  counted (withField report "comparison" (encode mode))
    [("inputs",encode w.inputs.length),("resultWords",encode w.outputs.length),("regions",encode w.regions.length),
     ("lexicalWorkers",encode (lexical.elim 0 (·.members.length))),("workers",encode c.image.all.length),("blocks",encode (c.image.all.map (·.worker.blocks.length)).sum)]

def renderedViews (catalog : Catalog) (input graph : Checked) (q : CheckedProc) (types : TypeProof graph q.decl.name)
    (units : Products) (named : Correspondence.Selection.Names) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone && (Native.ViewC.shape q).isSome)
  let name := d.name
  let request : Rendered.Request := {symbol := "vive_entry"}
  match Rendered.Views.emission request graph name units.external.get with
  | .error why => return unsupported graph name none why
  | .ok e =>
    let target := Thunk.mk fun _ => units.lowering.get.map (·.graph)
    match Rendered.Views.inspect e target types with
    | .error why => return withField (unsupported graph name none why) "established" (proved preflight ranges header)
    | .ok c => return describe c (Correspondence.Lexical.Borrowed.certifyClient catalog input graph named name).toOption

end Vive.Compiler.Coverage
