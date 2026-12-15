-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.ObjectWorkers
import Vive.Compiler.Coverage.Products

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def exportReport (e : Rendered.ObjectExports.Artifact p l root symbol action) (mode : ObjectProfile) :=
  let bounded := !e.wrapper.header.bounds.isEmpty
  let common := ["preflight_iff","runtime","resultBytes","inputBytes","frame"] ++ if bounded then ["intervals"] else []
  let public_ := fun name => "ViveProofs.Renderer.Objects.Public." ++ name
  let methods := if mode == .copy then
      "Vive.Compiler.Rendered.ObjectCopies.readArtifact" :: copyMethods ["dispatch","publicDefined","publicReturns"]
    else if mode == .motion then
      "Vive.Compiler.Rendered.ObjectProfiles.readArtifact" ::
      ["dispatch","publicDefined","publicReturns"].map ("ViveProofs.Renderer.Objects.Profile." ++ ·)
    else
      "Vive.Compiler.Rendered.ObjectExports.readArtifact" ::
      ["definition","declined","entered","execution","defined","produces","returns"].map public_
  let extra := if mode == .copy then
    ["Both speed settings preserve all public results and byte effects through a range copy, a typed fill or the checked loop and its continuation"]
    else if mode == .motion then
    ["In both speed settings the actual macro definitions select the validated C workers. Motion inside a worker preserves the public call result and every output byte"]
    else []
  let guardRule := if bounded then
      "Preflight checks the declared integer intervals on the C input values and all required pointer ranges. Rejection returns false before the worker and preserves the original bytes"
    else if e.wrapper.header.tests.isEmpty then
      "The public call passes its scalar inputs and stages the result under the writable result pointer contract"
    else "Preflight accepts exactly representable counts and addresses, alignment for nonempty typed inputs and disjoint ranges involving a writer. Rejection returns false before the worker with the original bytes"
  let inputs := e.worker.link.image.requirements
  let refs := if inputs.references.isEmpty then [] else ["Vive.Compiler.Rendered.ObjectExports.referenceGate"]
  let body := proved (methods ++ common.map public_ ++ refs) (extra ++
    ["The public C definition, pointer element types, nested worker declarations and labeled bodies are parsed from the complete export",
     guardRule,
     "An admitted public call publishes the original selected source's return flag. Source faults propagate through negative worker statuses and become public refusal. Earlier view edits remain visible on every exit",
     "Success publishes each live scalar result to its own pointer in little-endian order. Publication preserves the source's final input bytes, including other spans of the same allocation",
     "Every finite invocation in the model has defined behavior"])
    (mode.assumptions inputs ++ ["For an admitted call the initial slots have the declared types, occupancy and scalar representations. Each supplied view has its complete extent in a live backing allocation, and each result pointer denotes aligned writable storage",
     "Region sizes fit size_t, addresses do not wrap, and allocation bases support the alignments of typed window openings inside the worker",
     "The range helpers implement the specified policy, as proved for a checked active runtime header",
     "LP64 little-endian C ABI, valid restrict and typed pointers, integer macros, standard memcmp equality, arithmetic signed right shift, GCC/Clang overflow builtins and active C layout assertions. The C frontend, compilation and machine execution are trusted"])
  let w := e.wrapper.header
  let members := e.worker.link.image.all
  let blocks := (members.map fun f => (Native.ObjectC.Group.positions f.proc).length).sum
  let entries := [("workers",encode members.length),("blocks",encode blocks),("optimized",encode true),
    ("parameters",encode w.parameters.length),("results",encode (C.Objects.Public.destinations w.parameters).length),
    ("geometry",encode w.geometry.length),("ranges",encode w.tests.length)]
  counted body (if mode != .plain then ("profiles",encode (2 : Nat)) :: entries else entries)

private def profileReport (g : Checked) (l : Native.Lowering) (name : String) (product : C.Export) : Result Value := do
  let t ← Rendered.ObjectProfiles.prepare g l name product.unit
  ObjectProfile.compare fun read mode => do
    let both ← t.entry product "vive_entry" read
    return exportReport both.base mode

/-- Public C wrappers for typed objects and ordinary byte views. -/
def objectExport? (g : Checked) (q : CheckedProc) (units : Products) : Option Value := do
  let objects := objectWork g q
  unless objects do
    guard (borrowedInput q)
    guard (units.external.get.toOption.any fun e => !C.Preprocessor.Projection.sensitive e.unit)
  let name := q.decl.name
  let missing (why : String) := if Native.ObjectC.applicable g && q.decl.args.any (·.ty.isWindow)
    then some (unsupported g name none why) else none
  let .ok lowering := units.publicLowering.get | missing "missing public lowering"
  let raw := units.external.get
  if closedStorage g q then
    if let .ok cert := Rendered.ObjectStorage.readArtifact g name "vive_entry" [] raw then
      return storageReport cert.adapter.worker true
  if let .ok product := raw then
    if indexedStorage g q then
      if let .ok cert := Rendered.ObjectStorage.Indexed.entry? g name product.unit "vive_entry" then
        return indexReport cert.worker true
    if objects && C.Preprocessor.Projection.sensitive product.unit then
      match profileReport g lowering name product with
      | .ok report => return report
      | .error why => return ← missing why
  if q.decl.args.all Native.ObjectC.Incoming.supplied && sliceLeaf q lowering &&
      (Rendered.ObjectArguments.readArtifact g lowering name "vive_entry" raw).isOk then
    return incomingReport true
  else if (Rendered.BufferFactories.readArtifact g name "vive_entry" raw).isSome then return factoryReport true
  else match Rendered.ObjectExports.readArtifact g lowering name "vive_entry" raw with
  | .error why => missing why
  | .ok e => return exportReport e .plain

end Vive.Compiler.Coverage
