-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.FloatingHosted
import Vive.Compiler.Correspondence.Conversion.Unsigned
import Vive.Compiler.RenderedFloating
import Vive.Core.Native.FloatingC
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def assumptions (names : List String) : List String :=
  let ieee := if names.isEmpty then [] else
    ["The listed primitives round to nearest, ties to even, with gradual underflow and quiet arithmetic NaNs",
     "The runtime bitcast helpers preserve each bit of the indicated IEEE encoding"]
  ["The supplied argument tuple has the declared types and occupancy",
   "The modeled call has distinct writable objects for declared positions and valid restrict pointers",
   "The C frontend, standard macros, call ABI, C compilation and machine execution are trusted"] ++ ieee

/-- Check the public conversion formula independently of the root's spelling. -/
private def resultFacts (q : CheckedProc) (group := false) : List String × List String := Id.run do
  for p in [IEEE.Precision.binary32, .binary64] do
    if ((Correspondence.Conversion.signed p).check? q).isSome then
      let worker := if group then ["ViveProofs.Renderer.Floating.Conversion.signed_iff"] else []
      return (["ViveProofs.Arithmetic.Conversion.signed_result", "ViveProofs.Arithmetic.Floating.signedConvert_iff"] ++ worker,
        [s!"Every signed 64-bit input produces its nearest-even {p.spelling} encoding. Integer zero produces positive zero"])
  for up in [true, false] do
    if ((Correspondence.Conversion.unsigned up).check? q).isSome then
      let rounding := if up then "ceiling" else "truncation toward zero"
      return (["ViveProofs.Arithmetic.Conversion.unsigned_result", "ViveProofs.Arithmetic.Floating.Unsigned.result_bound"],
        [s!"Exactly the finite binary64 inputs in (−1, 2^64) succeed. The result word is the {rounding} of the input"])
  return ([], [])

private def optimized (chain : RenderedFloating.Chain graph l root) : Value :=
  let image := chain.steps.image
  let names := (image.primitives.map C.Floating.Primitive.spelling).eraseDups
  let forward := decide image.Forward
  let namesOfProofs := ["source_to_native", "native_to_source", "paired"] ++ (if forward then ["terminates"] else [])
  let claims := ["Every completed execution of the original Core graph has a matching modeled C return and conversely",
    "The status and public parameter values agree. Each finite C prefix is defined and corresponds to the typed optimized worker"] ++
    (if forward then ["Both workers terminate for every declared argument tuple"] else [])
  let (laws, results) := resultFacts chain.steps.original
  let body := proved (namesOfProofs.map ("ViveProofs.Renderer.Floating.Flow.Optimized." ++ ·) ++ laws) (claims ++ results)
    (assumptions names ++ ["Ordinary source execution with the closed provider",
      "Integer expressions use the scalar C model and specified word helpers"])
  counted body [("blocks", encode image.body.pcs.length), ("primitives", encode names), ("optimized", encode true)]

private def mixed (graph : Checked) (l : Native.Lowering) (root : String) (required : Bool)
    (workers : Thunk (Result (RenderedFloating.Workers l))) : Option Value :=
  let product := workers.get
  match RenderedFloating.Group.inspect graph l root product with
  | .error why =>
    match RenderedFloating.inspect graph l root product with
    | .error _ => optimizedMixed? graph l root product <|> if required then some (unsupported graph root none why) else none
    | .ok chain => some (optimized chain)
  | .ok issued =>
    let image := issued.image
    let names := (image.primitives.map C.Floating.Primitive.spelling).eraseDups
    let budget := image.budget?
    let exact := image.singleResult
    let primary := if names.isEmpty then "issued_bits" else if exact then "issued_unique" else "issued_required"
    let relation := [primary, "Paired.of_native", "Agreement.defined"] ++
      (if exact then ["Paired.of_return"] else []) ++ (if budget.isSome then ["Paired.terminates"] else [])
    let claims := ["The emitted C call group agrees on every finite prefix with a permitted execution of the selected typed Core workers",
      "Each C control label identifies its corresponding Core instruction, and every initialized numeric slot agrees",
      "Each modeled return has the same status and declared output types"] ++
      (if exact then ["The numerical result is unique. Completed runs match the deterministic reference in both directions"] else []) ++
      (if let some steps := budget then [s!"Every argument tuple returns within {steps.val} steps, including nested calls and returns"] else [])
    let (laws, results) := if exact then resultFacts image.proc (group := true) else ([], [])
    let body := proved (relation.map ("ViveProofs.Renderer.Floating.Group." ++ ·) ++ laws) (claims ++ results)
      (assumptions names ++ ["Integer expressions use the scalar C model and specified word helpers"])
    some <| counted body [("blocks", encode (image.members.map (·.pcs.length)).sum), ("workers", encode image.members.length), ("primitives", encode names), ("optimized", encode false)]

def repeatedWorker? (graph : Checked) (l : Native.Lowering) (root : String)
    (product : Result (Rendered.Emitted l)) : Option Value := do
  guard (RenderedFloating.Group.repeats graph)
  mixed graph l root false (.mk fun _ => RenderedFloating.Workers.read l product)

/-- Inspect floating workers using the original selected graph, even
    when the prepared lowering contains optimized procedures. -/
def renderedFloating? (graph : Checked) (l : Native.Lowering) (root : String)
    (worker : Thunk (Result (Rendered.Emitted l))) : Option Value := do
  let ⟨q, selected⟩ ← (graph.findProc? root).attach
  guard (RenderedFloating.Group.usesFloating graph q)
  let product := worker.get
  let workers := Thunk.mk fun _ => RenderedFloating.Workers.read l product
  if let some report := mixedServices? graph l root workers then return report
  let direct := RenderedFloating.Group.hasSlots q
  let raw := q.decl.slots.all fun s => (Native.FloatingC.Workers.storage s.ty).isSome
  let some source := if direct && raw then Reference.FloatingSequence.certify graph.records q else none
    | mixed graph l root direct workers
  match product.bind (Native.FloatingC.inspectSource selected source) with
  | .error why => return unsupported graph root none why
  | .ok checked =>
    let names := (checked.primitives.map C.Floating.Primitive.spelling).eraseDups
    let noArithmetic := names.isEmpty
    let claim := if noArithmetic then "ViveProofs.Renderer.Floating.issued_bits" else
      "ViveProofs.Renderer.Floating.issued_required"
    let body := proved
      [claim, "ViveProofs.Renderer.Floating.issued_canonical", "ViveProofs.Renderer.Floating.required_status"]
      ["The complete emitted C definition parses and terminates in the scalar C model",
       "Each finite prefix avoids undefined operations in the model",
       "Its status and every initialized numeric slot correspond to a permitted execution of the original selected Core worker",
       if noArithmetic then "The result matches the deterministic reference for any numerical platform" else
         "With canonical arithmetic NaNs the same result matches the deterministic reference"]
      (assumptions names)
    return counted body [("blocks", encode checked.image.definition.worker.blocks.length),
      ("primitives", encode names), ("optimized", encode false)]

end Vive.Compiler.Coverage
