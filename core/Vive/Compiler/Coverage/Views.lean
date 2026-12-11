-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Products
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Typing
import Vive.Compiler.Coverage.ViewNumeric
import Vive.Compiler.Coverage.ViewCopies
import Vive.Compiler.Rendered.Views
import Vive.Compiler.Rendered.Views.Profile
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

private def selection : List Bool → List String
  | [true] => ["__OPTIMIZE__ is defined and __OPTIMIZE_SIZE__ is absent in the active macro environment"]
  | [false] => ["__OPTIMIZE__ is absent or __OPTIMIZE_SIZE__ is defined in the active macro environment"]
  | _ => []

private def shuffles (workers : List (Core.Native.ViewC.Group.Member p texts)) :=
  workers.any fun f => f.worker.blocks.any (fun (_,b) => b matches .prefixScan _)

private def describe (c : Rendered.Views.Artifact req graph name output)
    (lexical : Option (Correspondence.Lexical.Borrowed.Certificate program graph name name)) (profiles : List Bool := []) (also : List String := []) (copies := false) (lanes := false) : Value :=
  let copies := copies || ViewCopies.used c.image.all
  let vector := if lanes || shuffles c.image.all then
    ["The speed profile enables unsigned byte vectors and __builtin_shufflevector with VV_LANES_PORTABLE absent. Vector comparisons yield all ones for true and zero for false"] else []
  let w := c.header.wrapper
  let control := if w.strict then ["ViveProofs.Renderer.Views.ABI.controlled_source_iff"] else []
  let configured := if profiles.isEmpty then [] else
    ["Vive.C.Preprocessor.Projection.body","ViveProofs.Renderer.Views.ABI.configured_eq","ViveProofs.Renderer.Views.ABI.configured_source_iff"]
  let source := if lexical.isSome then
    [if profiles.isEmpty then "ViveProofs.Renderer.Views.Document.lexical_iff" else "ViveProofs.Renderer.Views.ABI.configured_lexical_iff"]
    else []
  let semantics := if lexical.isSome then
    ["The resolved lexical program and public C call admit exactly the same finite results, including all byte edits and every result word"]
    else []
  let report := proved (preflight ++ ["ViveProofs.Renderer.Views.ABI.source_iff","ViveProofs.Renderer.Views.ABI.refusal",
    "ViveProofs.Renderer.Views.ABI.Response.load","ViveProofs.Renderer.Views.ABI.defined"] ++ configured ++ control ++ source ++ ViewCopies.names copies)
    (ranges ++ ViewNumeric.admission w.strict ++ [
      "Every finite call agrees with the selected Reference graph in both directions, including nested calls and checked windows",
      "The worker confines its edits to mutable input regions. Success publishes each result word in order. Refusal retains preceding edits and preserves the caller's result words",
      "On return every input view observes the worker's final bytes through its original allocation and offset"] ++ semantics ++ ViewCopies.guarantees copies)
    (header ++ ViewNumeric.assumptions c.image.all also ++ [
      "Live backing for nonempty input views, correctly typed arguments and aligned writable uint64_t result objects",
      "Synchronous calls with separate automatic storage and sufficient stack space. Target byte order for result publication"] ++ selection profiles ++ ViewCopies.requires copies ++ vector)
  let mode := if profiles.length > 1 then "target profiles" else if c.path.isDirect then "direct" else "optimized"
  counted (withField report "comparison" (encode mode))
    [("inputs",encode w.inputs.length),("resultWords",encode w.outputs.length),("regions",encode w.regions.length),
     ("lexicalWorkers",encode (lexical.elim 0 (·.members.length))),("workers",encode c.image.all.length),("blocks",encode (c.image.all.map (·.worker.blocks.length)).sum)]

def renderedViews (catalog : Catalog) (input graph : Checked) (q : CheckedProc) (types : Typing.CheckResult graph q.decl.name)
    (units : Products) (named : Correspondence.Selection.Names) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone && (Native.ViewC.shape q).isSome)
  let name := d.name
  let request := units.request
  match Rendered.Views.emission request graph name units.external.get with
  | .error why => return unsupported graph name none why
  | .ok e =>
    let target := Rendered.Candidate.from units.lowering
    let lexical := Thunk.mk fun _ => (Correspondence.Lexical.Borrowed.certifyClient catalog input graph named name).toOption
    match Rendered.Views.inspect e target types with
    | .ok c => return describe c lexical.get
    | .error why =>
      let gap := withField (unsupported graph name none why) "established" (proved preflight ranges header)
      unless C.Preprocessor.Projection.sensitive e.product.unit do return gap
      let variant := fun fast =>
        Rendered.Views.emission request graph name (Rendered.Views.Profile.output (some fast) units.external.get) >>=
          fun v => Rendered.Views.inspect v target types
      let cold := variant false
      let hot := variant true
      unless cold.isOk || hot.isOk do return gap
      let first := match cold with
        | .ok c => describe c lexical.get [false]
        | .error reason => unsupported graph name none reason
      let second := match hot with
        | .ok c => describe c lexical.get [true]
        | .error reason => unsupported graph name none reason
      let report := match cold,hot with
        | .ok c,.ok both => describe c lexical.get [false,true] (ViewNumeric.primitives both.image.all) (ViewCopies.used both.image.all) (shuffles both.image.all)
        | _,_ => gap
      return withField report "profiles" (.object [("sizeOrUnoptimized",first),("speed",second)])

end Vive.Compiler.Coverage
