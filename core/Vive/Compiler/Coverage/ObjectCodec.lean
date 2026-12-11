-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Coverage.StorageChecks
import Vive.Core.Reference.ObjectCodec.Check
import Vive.Core.Check.Capabilities

namespace Vive.Compiler.Coverage
open Core ProofReport

private def claims (supplied projected : Bool) (via : List String) :=
  let names := ["certify", "Plan.serial", "geometry", "decode_iff", "refusal", "encode_iff", "Update.unique",
    "read_write", "write_read", "normalized", "Current.read", "Current.project", "Current.write", "Current.observedRead",
    "Current.observedProject", "Current.observedWrite", "Current.roundtrip", "Current.exact"]
  let names := names ++ if projected then ["describes_iff", "resolved", "declaration", "Current.published",
    "byteResolved", "byteDeclaration", "Current.publishedBytes",
    "Published.read", "Published.write", "Focus.nested", "Focus.reused", "Focus.differentFields",
    "Focus.differentElements", "Path.unaffected"] else []
  let proofs := names.map ("Vive.Core.Reference.ObjectCodec." ++ ·) ++ via
  let facts := [
    "Reading an element or projecting one of its members succeeds exactly when the index is in range and the complete parent represents a logical value. Scalar encodings use little-endian bytes, checked integer domains, two’s complement, boolean 0 or 1, and exact floating-point bits",
    "Fixed arrays follow element order and products use the computed, nonoverlapping field offsets. An in-range write places each scalar member’s low bytes and preserves every other byte, including padding. These conditions uniquely determine the physical result",
    "Writing back a decoded value restores the entire byte array. Reading back a write interprets the emitted bits in their declared domains and recovers the original value exactly when it is representable. This holds for every typed value of unrestricted 64-bit integers, octets, floats and their aggregates"]
  let facts := facts ++ if projected then [
    "The recorded names identify the declared fields and their physical offsets. A byte window spans the selected unrestricted, padding-free member at stride one. Reading the typed window selects that exact member or fixed-array element of the logical parent, including through nested projections",
    "Writing a representable value through a typed projection has the same effect as replacing that member in the logical parent and storing the whole object. A read through the same descriptor returns the new value. Writes through different sibling names or distinct indices of the same projected array commute"] else []
  let inputs := ["Typed input slots and complete backing for each literal and input interval, including the full element stride of a typed view. Vacancies are in bounds and the last region, if present, is occupied"]
  let assumptions := if supplied then inputs ++ ["Provider replies satisfy the typed publication and byte-region contract"] else inputs
  (if supplied then conditional else proved) proofs facts assumptions

private def encoding (checks : EntryChecks graph root) (storage : StorageChecks graph) : JsonOutput.Value :=
  match storage.views.get.bind (fun views => Reference.ObjectCodec.withViews graph views.down) with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ =>
    let projected := graph.procs.any (fun q => q.code.any (· matches .step (.object (.project ..)) ..))
    let supplied := graph.procs.any (·.decl.nativeLeaf.isSome)
    if let some (.ok tree) := checks.tree then
      let route := match tree with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
      claims supplied projected ["Vive.Core.Reference.ByteOrigin.Plan." ++ route, "Vive.Core.Reference.ObjectCodec.Plan.worker"]
    else if !graph.procs.any Capabilities.usesSchedule && (checks.frame.isOk || checks.hosted.any Except.isOk) then
      claims supplied projected []
    else if let some (.error e) := checks.tree then unsupported graph e.procedure e.pc e.reason
    else unsupported graph root none "missing typed frame certificate for object storage"

def objectEncoding (checks : EntryChecks graph root) (storage : StorageChecks graph) :=
  if graph.procs.any (fun q => q.code.any Reference.ObjectCodec.encoded) then
    [("objectEncoding", encoding checks storage)]
  else []

end Vive.Compiler.Coverage
