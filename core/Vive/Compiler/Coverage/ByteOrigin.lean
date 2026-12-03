-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.ByteOrigin

namespace Vive.Compiler.Coverage
open Core ProofReport

private def accepted (external_ : Bool) (tree : Option String) : JsonOutput.Value :=
  let dispatch := match tree with
    | some name => ["Plan." ++ name, "Snapshot.reads", "Snapshot.prepared", "Snapshot.restored"]
    | none => ["Replies.boundary", "Plan.callback", "Plan.visited", "Plan.visiting"]
  let proofs := ["certify", "Plan.prefix", "Plan.reads", "Plan.provider", "Position.origin", "Session.call",
    "Reads.load", "Reads.store", "Reads.textEq", "Reads.objectView", "Returned.source", "Returned.declared",
    "Returned.linked", "Returned.backed"] ++ dispatch
  let facts := ["At every selected read, update or argument transfer, the region of each byte descriptor is occupied and its start plus length fits. This includes descriptors nested in aggregates and containers",
    "A descriptor used by an invocation is enclosed by a literal, an incoming descriptor or a live temporary octet loan. Prepared call windows preserve that backing. Each lane of an accepted byte load or store has a physical byte in its region",
    "On either ordinary return, each descriptor in an argument position has backing in a literal or one of the original inputs. A declared borrowed result starting in a vacant slot resolves to a named input if dependent arguments were supplied within their declared sources"]
  let inputs := ["Entry occupancy and layouts are as declared. Every input descriptor, including nested values, and each literal interval is backed by the initial byte store. Vacancy indices are in bounds and the last region, when present, is occupied"]
  let assumptions := inputs ++ (if tree.isNone then
    ["The serial driver makes typed handler invocations, interleaves only permitted edits and stages the declared outputs. Nested replies obey the region contract. For reads inside a handler, the borrowed callback arguments are subranges of driver inputs"]
    else if external_ then
    ["Provider replies to typed requests satisfy the declared publication and byte-edit contract"] else [])
  (if external_ then conditional else proved) (proofs.map ("Vive.Core.Reference.ByteOrigin." ++ ·)) facts assumptions

private def reentrant (graph : Checked) (checks : EntryChecks graph root) :=
  !graph.procs.any Capabilities.usesSchedule && graph.procs.any (·.decl.callback.isSome) &&
    (checks.hosted.any Except.isOk || checks.frame.isOk) && Reference.ByteOrigin.receivers graph &&
    graph.procs.all fun q => q.decl.nativeLeaf.isNone || (Reference.Provider.certify (Inspect.declarations graph) graph q).isOk

private def status (graph : Checked) (root : String) (checks : EntryChecks graph root) : JsonOutput.Value :=
  match Reference.ByteOrigin.certify graph, checks.tree with
  | .ok _, some (.ok t) =>
    let via := match t with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
    accepted (graph.procs.any (·.decl.nativeLeaf.isSome)) (some via)
  | .error e, _ => unsupported graph e.procedure e.pc e.reason
  | _, tree =>
    if reentrant graph checks then accepted true none
    else if let some (.error e) := tree then unsupported graph e.procedure e.pc e.reason
    else unsupported graph root none "missing typed frame proof for byte descriptors"

def byteOrigins (graph : Checked) (root : String) (checks : EntryChecks graph root) :=
  let present := graph.procs.any (fun q => q.decl.slots.any (fun s => s.ty.isByteView || s.ty == .host .text))
  if present then [("byteOrigins",status graph root checks)] else []

end Vive.Compiler.Coverage
