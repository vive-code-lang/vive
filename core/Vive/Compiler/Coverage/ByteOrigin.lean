-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Check.Capabilities
import Vive.Compiler.Coverage.StorageChecks
import Vive.Core.Reference.Provider.Boundary

namespace Vive.Compiler.Coverage
open Core ProofReport

private def accepted (physical external_ : Bool) (tree : Option String) : JsonOutput.Value :=
  let dispatch := match tree with
    | some name => ["Plan." ++ name, "Snapshot.reads", "Snapshot.prepared", "Snapshot.restored"]
    | none => ["Replies.boundary", "Plan.callback", "Plan.visited", "Plan.visiting"]
  let basis := if physical then ["certifyPhysical", "Plan.spans", "Session.transferred", "Spans.objectView", "Spans.objectRead",
    "Spans.objectWrite", "Spans.objectProject", "Returned.covered"] ++
      (if tree.isSome then ["Snapshot.spans", "Snapshot.transferred"] else ["Plan.visitSpans"]) else ["certify"]
  let proofs := basis ++ ["Plan.prefix", "Plan.reads", "Plan.provider", "Position.origin", "Session.call",
    "Reads.load", "Reads.store", "Reads.textEq", "Reads.objectView", "Returned.source", "Returned.declared",
    "Returned.linked", "HeldResult.storage", "Held.backing", "Returned.backed"] ++ dispatch
  let facts := ["At every selected read, update or argument transfer, each byte interval fits an occupied region or immutable storage. This includes descriptors nested in aggregates and containers",
    "A descriptor used by an invocation is enclosed by a literal, an incoming descriptor, immutable octets or a live temporary octet loan. Prepared call windows preserve that backing. Each lane of an accepted byte load or store has backing. A store into immutable backing refuses",
    "On either ordinary return, each external descriptor in an argument position has backing in a literal or one of the original inputs. A fresh declared external result resolves to a named input if dependent arguments were supplied within their declared sources. A fresh result may introduce immutable octets only for bytes naming a shared storage input"]
  let facts := facts ++ if physical then
    ["A typed view occupies its element count times the declared layout size in bytes. An opened subrange lies within its parent. At an in-range read or write every byte of that element is backed. The read returns the decoded value or refuses an invalid representation. The write preserves bytes outside scalar members, including padding. A projected member range lies within the selected parent element"] else []
  let inputs := ["Entry occupancy and layouts are as declared. Every input descriptor, including nested values, and each literal interval fits its initial byte region or immutable backing. Vacancy indices are in bounds and the last region, when present, is occupied"]
  let inputs := inputs ++ if physical then ["Each incoming typed view fits its region at the element stride of its declared layout"] else []
  let assumptions := inputs ++ (if tree.isNone then
    ["The serial driver makes typed handler invocations, interleaves only permitted edits and stages the declared outputs. Nested replies obey the region contract. For reads inside a handler, the borrowed callback arguments are subranges of driver inputs"]
    else if external_ then
    ["Provider replies to typed requests satisfy the declared publication and byte-edit contract"] else [])
  (if external_ then conditional else proved) (proofs.map ("Vive.Core.Reference.ByteOrigin." ++ ·)) facts assumptions

private def reentrant (graph : Checked) (checks : EntryChecks graph root) :=
  !graph.procs.any Capabilities.usesSchedule && graph.procs.any (·.decl.callback.isSome) &&
    (checks.hosted.any Except.isOk || checks.frame.isOk) && Reference.ByteOrigin.receivers graph &&
    graph.procs.all fun q => q.decl.nativeLeaf.isNone || (Reference.Provider.certify graph.declarations graph q).isOk

private def measure (storage : StorageChecks g) : Certification.Result Bool := do
  let loans ← storage.loans.get
  if g.procs.any (fun q => q.decl.slots.any (·.ty.isTypedView)) then
    match storage.views.get with
    | .ok _ => return true
    | .error e => if (Reference.ByteOrigin.withLoans g loans.down).isOk then return false else throw e
  else (Reference.ByteOrigin.withLoans g loans.down).map (fun _ => false)

private def status (checks : EntryChecks graph root) (storage : StorageChecks graph) : JsonOutput.Value :=
  match measure storage, checks.tree with
  | .ok physical, some (.ok t) =>
    let via := match t with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
    accepted physical (graph.procs.any (·.decl.nativeLeaf.isSome)) (some via)
  | .error e, _ => unsupported graph e.procedure e.pc e.reason
  | .ok physical, tree =>
    if reentrant graph checks then accepted physical true none
    else if let some (.error e) := tree then unsupported graph e.procedure e.pc e.reason
    else unsupported graph root none "missing typed frame proof for byte descriptors"

def byteOrigins (checks : EntryChecks graph root) (storage : StorageChecks graph) :=
  let present := graph.procs.any (fun q => q.decl.slots.any (fun s => s.ty.isWindow || s.ty == .host .text))
  if present then [("byteOrigins",status checks storage)] else []

end Vive.Compiler.Coverage
