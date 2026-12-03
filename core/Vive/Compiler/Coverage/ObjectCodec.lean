-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.ObjectCodec

namespace Vive.Compiler.Coverage
open Core ProofReport

private def claims (supplied : Bool) (via : List String) :=
  let names := ["certify", "Plan.serial", "geometry", "decode_iff", "refusal", "encode_iff", "Update.unique",
    "read_write", "write_read", "normalized", "Current.read", "Current.project", "Current.write", "Current.observedRead",
    "Current.observedProject", "Current.observedWrite", "Current.roundtrip", "Current.exact"]
  let proofs := names.map ("Vive.Core.Reference.ObjectCodec." ++ ·) ++ via
  let facts := [
    "Reading an element or projecting one of its members succeeds exactly when the index is in range and the complete parent represents a logical value. Scalar encodings use little-endian bytes, checked integer domains, two’s complement, boolean 0 or 1, and exact floating-point bits",
    "Fixed arrays follow element order and products use the computed, nonoverlapping field offsets. An in-range write places each scalar member’s low bytes and preserves every other byte, including padding. These conditions uniquely determine the physical result",
    "Writing back a decoded value restores the entire byte array. Reading back a write interprets the emitted bits in their declared domains and recovers the original value exactly when it is representable. This holds for every typed value of unrestricted 64-bit integers, octets, floats and their aggregates"]
  let inputs := ["Typed input slots and complete backing for each literal and input interval, including the full element stride of a typed view. Vacancies are in bounds and the last region, if present, is occupied"]
  let assumptions := if supplied then inputs ++ ["Provider replies satisfy the typed publication and byte-region contract"] else inputs
  (if supplied then conditional else proved) proofs facts assumptions

private def encoding (graph : Checked) (root : String) (checks : EntryChecks graph root) : JsonOutput.Value :=
  match Reference.ObjectCodec.certify graph with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ =>
    let supplied := graph.procs.any (·.decl.nativeLeaf.isSome)
    if let some (.ok tree) := checks.tree then
      let route := match tree with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
      claims supplied ["Vive.Core.Reference.ByteOrigin.Plan." ++ route, "Vive.Core.Reference.ObjectCodec.Plan.worker"]
    else if !graph.procs.any Capabilities.usesSchedule && (checks.frame.isOk || checks.hosted.any Except.isOk) then
      claims supplied []
    else if let some (.error e) := checks.tree then unsupported graph e.procedure e.pc e.reason
    else unsupported graph root none "missing typed frame certificate for object storage"

def objectEncoding (graph : Checked) (root : String) (checks : EntryChecks graph root) :=
  if graph.procs.any (fun q => q.code.any Reference.ObjectCodec.encoded) then
    [("objectEncoding", encoding graph root checks)]
  else []

end Vive.Compiler.Coverage
