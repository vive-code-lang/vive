-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.OctetLifetime

namespace Vive.Compiler.Coverage
open Core ProofReport Reference.OctetLifetime

private def accepted (external_ : Bool) (tree : String) : JsonOutput.Value :=
  let proofs := ["certify","Covers.prefix","Covers.serial","Covers.provider","Covers." ++ tree,"Running.focus",
    "Session.live","Session.prepared","Session.retiring","Session.retiringElements","Recovered.shared","Recovered.exclusive",
    "Reclaimed.contents","Inventory.sole","Running.restored","Running.preserves","Running.noEscape"]
  let facts := ["Each temporary loan holds a fresh whole region containing the initialized bytes of its buffer, shared buffer reference, octet slice or inline scalar array. All windows prepared from one loan share its region and stay in bounds",
    "A shared return preserves the source value. An exclusive return publishes the current buffer bytes with the original capacity and length or decodes the edited array at its declared type and extent. Either return retires precisely its own region and preserves every other occupied byte",
    "On either ordinary root exit, region count, occupied extents, vacancy positions and incoming descriptors are restored. A region held by a temporary loan at any worker during the run is absent at that exit",
    "Existing valid input views retain backing at every successful prefix of a typed provider execution or hosted worker schedule"]
  let inputs := ["Entry occupancy and layouts are as declared. All initial vacant indices are in range and the last region, when present, is occupied"]
  let assumptions := inputs ++ (if external_ then
    ["Typed provider replies satisfy the declared publication and byte-edit contract, preserving incoming descriptors and region extents"] else [])
  (if external_ then conditional else proved) (proofs.map ("Vive.Core.Reference.OctetLifetime." ++ ·)) facts assumptions

private def status (graph : Checked) (root : String) (checks : EntryChecks graph root) : JsonOutput.Value :=
  match Reference.OctetLifetime.certify graph, checks.tree with
  | .ok _, some (.ok t) =>
    let via := match t with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
    accepted (graph.procs.any (·.decl.nativeLeaf.isSome)) via
  | .error e, _ | _, some (.error e) => unsupported graph e.procedure e.pc e.reason
  | _, _ => unsupported graph root none "missing typed frame proof for temporary byte storage"

def octetLoans (graph : Checked) (root : String) (checks : EntryChecks graph root) :=
  if graph.procs.any Reference.OctetLifetime.uses then [("octetLoans",status graph root checks)] else []

end Vive.Compiler.Coverage
