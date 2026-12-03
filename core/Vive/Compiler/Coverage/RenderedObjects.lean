-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
import Vive.Compiler.Rendered.Objects

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def summary (l : Native.Lowering) (external_ : Bool) : Value :=
  let base := "Vive.Core.Native.ObjectC."
  let names := ["Covers.linked","Covers.step","Linked.run","Linked.exec","Linked.projected","Linked.projectedBytes","ABI.Profile.typed",
    "ABI.Physical.geometry","ABI.Physical.selected","Covers.site","Captured.worker","Captured.eval","Captured.exec","Matches.status","Matches.storage",
    "Matches.rejection","absolute","equivalent","copied","valid","Certificate.receive","Certificate.stored",
    "Certificate.projected","Certificate.refusedProjection","Lens.reader","Lens.write","Lens.nested","Lens.reused",
    "Lens.sibling","Lens.commute"]
  let unit := if external_ then ["ViveProofs.Renderer.Objects.source","ViveProofs.Renderer.Objects.exported","Vive.Compiler.Rendered.Objects.readArtifact","Vive.Compiler.Rendered.Objects.Issued.exec"]
    else [base ++ "verify",base ++ "Issued.exec"]
  let body := proved ("ViveProofs.Renderer.Objects.asserted" :: unit ++ names.map (base ++ ·))
    ["Every reachable object operation in the prepared ordinary workers has a certified C statement at its PC label in the emitted unit",
     "The C reader recovers its execution context from the actual typedefs, active C layout assertions and worker variables. Each named field alias selects its declared ordinal and byte offset",
     "Evaluating that labeled statement gives the reference status, continuation, destination value and complete allocation table. Refusal publishes nothing",
     "Projection checks the enclosing value. A byte child spans the selected unrestricted member without padding. Reading a typed child selects the named field, and a representable write replaces it in the enclosing value. Sibling reads are preserved and disjoint stores commute",
     "Stores preserve destination padding. Empty windows retain the parent pointer. Array fill publishes the same repeated value"]
    ["At the selected block, initialized operands in the physical homes correspond to their Core slots and each view covers the declared extent in a live allocation",
     "LP64 little-endian native ABI with standard scalar sizes and alignment, active generated declarations, separate valid storage for memcpy and stable source values during fill",
     "Window opening uses representable addresses and a region base aligned to the element type. The absolute test characterizes other origins",
     "The claim concerns one reached block. Control flow to that block, C headers and macros, ABI realization, C compilation and machine execution are assumed"]
  let stage := if external_ then "export" else "lowering"
  let report := withField body "stage" (encode stage)
  counted report [("blocks",encode (Native.ObjectC.count l)),("workers",encode (l.workerFrames.countP (Native.ObjectC.uses ·.proc)))]

/-- Inspect the actual public export when available. A private
    lowering can supply the same statement-level evidence. -/
def renderedObjects? (graph : Checked) (root : String) (units : Products) : Option Value := do
  guard (Native.ObjectC.applicable graph)
  if let .ok art := Rendered.Objects.readArtifact {symbol := "vive_entry"} graph root units.external.get then
    return summary art.callable.lowering true
  match units.lowering.get with
  | .error why => return unsupported graph root none why
  | .ok l =>
    match Native.ObjectC.verify l root with
    | .ok _ => return summary l false
    | .error e => return unsupported l.graph e.procedure e.pc e.reason

end Vive.Compiler.Coverage
