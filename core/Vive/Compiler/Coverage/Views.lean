-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Products
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Typing
import Vive.Compiler.Coverage.ViewNumeric
import Vive.Compiler.Coverage.ViewCopies
import Vive.Compiler.Rendered.Views
import Vive.Compiler.Rendered.Views.Profile

/-! The declaration report checks one external byte-view export.
    Successful preflight remains visible when the worker proof
    stops at a subsequent instruction. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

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

private structure Helpers where
  vectors : Bool := false
  repeats : Bool := false
  needles : Bool := false
  relocations : Bool := false
  spans : Bool := false
  rows : Bool := false
  moves : Bool := false

private def helpers (workers : List (Core.Native.ViewC.Group.Member p texts)) (also : Helpers := {}) :=
  workers.foldl (fun us f => f.worker.blocks.foldl (fun acc (_,b) => match b with
    | .relocate _ => {acc with relocations := true}
    | .spanCopy _ => {acc with spans := true}
    | .window w _ _ => {acc with rows := acc.rows || w.bounds?.any (·.series?.isSome)}
    | .memmove _ => {acc with moves := true}
    | .prefixScan _ => {acc with vectors := true}
    | .seeking plan => match plan.query with
      | .needle => {acc with needles := true}
      | .repeated => {acc with repeats := true}
      | _ => acc
    | _ => acc) us) also

private def Helpers.contract (selected : Helpers) : List String × List String :=
  let ordered := if selected.relocations then ["ViveProofs.Renderer.Views.Group.relocationLinked"] else []
  let spans := if selected.spans then ["ViveProofs.Renderer.Views.Group.spanCopyLinked"] else []
  let moves := if selected.moves then ["ViveProofs.Renderer.Views.Group.memmoveLinked"] else []
  let rows := if selected.rows then ["ViveProofs.Renderer.Views.Loans.Rows.linked"] else []
  let footprint := if selected.rows then
    ["Linking vv_byte_windows_fit requires a header accepted by ViveProofs.Renderer.Views.Loans.Rows.helper and Vive.C.Scalar.Header.Product.inspect for the active __SIZEOF_INT128__ setting"] else []
  let addresses := if selected.relocations || selected.spans || selected.moves then
    ["Distinct live allocation bytes have distinct representable, nonnull addresses"] else []
  let copy := if selected.relocations then
    ["Linking the trip and span tests and vv_copy_ordered uses a header accepted by ViveProofs.Renderer.Views.Relocate.Runtime.read?"]
    else if selected.spans then ["Linking vv_copy_ordered uses a header accepted by Vive.C.Copying.Ordered.Checked"] else []
  let move := if selected.moves then ["C memmove copies the original source bytes, including when the spans overlap"] else []
  let needle := if selected.needles then ["ViveProofs.Renderer.Views.Seeking.first_match"] else []
  let libc := if selected.needles then
    ["C memchr returns a pointer to the first matching byte in the requested span, or null if there is none"] else []
  let word := if selected.repeats then ["ViveProofs.Renderer.Views.Seeking.repeatedWord"] else []
  let search := if selected.repeats then
    ["The runtime vv_byte_mismatch helper reads only the fitted span, preserves its bytes and reports the first index whose byte differs from the full search word or that every byte matches"] else []
  let vector := if selected.vectors then
    ["The speed profile enables unsigned byte vectors and __builtin_shufflevector with VV_LANES_PORTABLE absent. Vector comparisons yield all ones for true and zero for false"] else []
  (word ++ needle ++ ordered ++ spans ++ moves ++ rows,vector ++ search ++ libc ++ addresses ++ copy ++ move ++ footprint)

private def workerCounts (c : Rendered.Views.Body graph root sym unit) :=
  [("workers",encode c.image.all.length),("blocks",encode (c.image.all.map (·.worker.blocks.length)).sum)]

private def workerEvidence (c : Rendered.Views.Body graph root sym unit)
    (profiles := false) (extra : Helpers := {}) (also : List String := []) (copies := false) :=
  let (rules,requirements) := (helpers c.image.all extra).contract
  let configured := if profiles then ["Vive.C.Preprocessor.Projection.selected","Vive.C.Preprocessor.Projection.body"] else []
  let report := proved
    (["Vive.Compiler.Rendered.Views.readBody","ViveProofs.Renderer.Views.Body.source_to_c",
      "ViveProofs.Renderer.Views.Body.c_to_source","ViveProofs.Renderer.Views.Body.defined"] ++ configured ++ rules)
    ["Completed worker calls agree with the selected Reference graph in both directions on status, live slots and the final byte heap. Byte writes stay within the mutable input regions",
     "Every finite worker run is defined in the model. Public pointer checks and result publication require separate evidence"]
    (["The entry operands have the declared types, occupancy and live backing. They satisfy the worker's checked separation requirements",
      "The C model and Reference start from the same live values and byte regions. Calls use separate automatic storage and sufficient stack space",
      "LP64 C ABI, valid pointer and restrict contracts, modeled arithmetic and runtime helpers. C compilation and machine execution remain trusted"] ++
      ViewNumeric.assumptions c.image.all also ++ ViewCopies.requires (copies || ViewCopies.used c.image.all) ++ requirements)
  let mode := if profiles then "target profiles" else if c.path.isDirect then "direct" else "optimized"
  counted (withField report "comparison" (encode mode)) (workerCounts c)

/-- Check a byte worker even when the public ABI is outside the supported
    layouts. If selection matters, both emitted speed profiles must pass. -/
def viewWorker? (graph : Checked) (l : Native.Lowering) (name : String) (types : Typing.CheckResult graph name)
    (product : Thunk (Result (Rendered.Emitted l))) : Option Value := do
  guard (Native.ViewC.shape (← graph.findProc? name)).isSome
  let u ← product.get.toOption
  let candidate := Rendered.Candidate.from (Thunk.pure (.ok l))
  let read := fun unit => (Rendered.Views.readBody graph name (l.toModule.symbol name) unit candidate types).toOption
  unless C.Preprocessor.Projection.sensitive u.unit do return workerEvidence (← read u.unit)
  let cold ← read (← C.Preprocessor.Projection.specialize false u.unit)
  let hot ← read (← C.Preprocessor.Projection.specialize true u.unit)
  return workerEvidence cold true (helpers hot.image.all) (ViewNumeric.primitives hot.image.all) (ViewCopies.used hot.image.all)

private def describe (c : Rendered.Views.Artifact req graph name output)
    (profiles : List Bool := []) (also : List String := []) (copies := false) (extra : Helpers := {}) : Value :=
  let copies := copies || ViewCopies.used c.image.all
  let (rules,requirements) := (helpers c.image.all extra).contract
  let w := c.header.wrapper
  let control := if w.strict then ["ViveProofs.Renderer.Views.ABI.controlled_source_iff"] else []
  let configured := if profiles.isEmpty then [] else
    ["Vive.C.Preprocessor.Projection.body","ViveProofs.Renderer.Views.ABI.configured_eq","ViveProofs.Renderer.Views.ABI.configured_source_iff"]
  let report := proved (preflight ++ ["ViveProofs.Renderer.Views.ABI.source_iff","ViveProofs.Renderer.Views.ABI.refusal",
    "ViveProofs.Renderer.Views.ABI.Response.load","ViveProofs.Renderer.Views.ABI.defined"] ++ configured ++ control ++ ViewCopies.names copies ++ rules)
    (ranges ++ ViewNumeric.admission w.strict ++ [
      "Every finite call agrees with the selected Reference graph in both directions, including nested calls and checked windows",
      "The worker confines its edits to mutable input regions. Success publishes each result word in order. Refusal retains preceding edits and preserves the caller's result words",
      "On return every input view observes the worker's final bytes through its original allocation and offset"] ++ ViewCopies.guarantees copies)
    (header ++ ViewNumeric.assumptions c.image.all also ++ [
      "Live backing for nonempty input views, correctly typed arguments and aligned writable uint64_t result objects",
      "Synchronous calls with separate automatic storage and sufficient stack space. Target byte order for result publication"] ++ selection profiles ++ ViewCopies.requires copies ++ requirements)
  let mode := if profiles.length > 1 then "target profiles" else if c.path.isDirect then "direct" else "optimized"
  counted (withField report "comparison" (encode mode))
    ([("inputs",encode w.inputs.length),("resultWords",encode w.outputs.length),("regions",encode w.regions.length)] ++ workerCounts c.toBody)

def renderedViews (graph : Checked) (q : CheckedProc) (types : Typing.CheckResult graph q.decl.name)
    (units : Products) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone && (Native.ViewC.shape q).isSome)
  let name := d.name
  let request := units.request
  match Rendered.Views.emission request graph name units.external.get with
  | .error why => return unsupported graph name none why
  | .ok e =>
    let target := Rendered.Candidate.from units.lowering
    match Rendered.Views.inspect e target types with
    | .ok c => return describe c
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
        | .ok c => describe c [false]
        | .error reason => unsupported graph name none reason
      let second := match hot with
        | .ok c => describe c [true]
        | .error reason => unsupported graph name none reason
      let report := match cold,hot with
        | .ok c,.ok both => describe c [false,true] (ViewNumeric.primitives both.image.all) (ViewCopies.used both.image.all) (helpers both.image.all)
        | _,_ => gap
      return withField report "profiles" (.object [("sizeOrUnoptimized",first),("speed",second)])

end Vive.Compiler.Coverage
