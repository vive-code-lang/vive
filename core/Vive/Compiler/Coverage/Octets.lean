-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.OctetLifetime.Check

namespace Vive.Compiler.Coverage
open Core ProofReport Reference.OctetLifetime

private def accepted (external_ temporary shared : Bool) (tree : String) : JsonOutput.Value :=
  let proofs := ["certify","Covers.prefix","Covers.serial","Covers.provider","Covers." ++ tree,"Running.focus"] ++
    (if temporary then ["Session.live","Session.prepared","Session.retiring","Session.retiringElements",
      "Recovered.shared","Recovered.exclusive","Reclaimed.contents","Inventory.sole","Running.noEscape"] else []) ++
    (if shared then ["issueShared","sharedWindow","valid_immutable"] else []) ++ ["Running.restored","Running.preserves"]
  let facts := if temporary then
    ["Each temporary loan holds a fresh whole region containing the initialized bytes of its buffer, shared buffer reference, octet slice or inline scalar array. All windows prepared from one loan share its region and stay in bounds",
     "A shared return preserves the source value. An exclusive return publishes the current buffer bytes with the original capacity and length or decodes the edited array at its declared type and extent. Either return retires precisely its own region and preserves every other occupied byte",
     "A region held by a temporary loan at any worker during the run is absent at either ordinary root exit"] else []
  let facts := facts ++ if shared then
    ["Each immutable grant retains exactly the initialized octets selected from the live array, buffer, shared reference or slice. Issuing the descriptor leaves the region store unchanged",
     "A byte window opened within that image retains the same immutable bytes and remains valid in any region store"] else []
  let facts := facts ++ ["On either ordinary root exit, region count, occupied extents, vacancy positions and incoming descriptors are restored",
    "Existing valid input views retain backing at every successful prefix of a typed provider execution or hosted worker schedule"]
  let inputs := ["Entry occupancy and layouts are as declared. All initial vacant indices are in range and the last region, when present, is occupied"]
  let assumptions := inputs ++ (if external_ then
    ["Typed provider replies satisfy the declared publication and byte-edit contract, preserving incoming descriptors and region extents"] else [])
  (if external_ then conditional else proved) (proofs.map ("Vive.Core.Reference.OctetLifetime." ++ ·)) facts assumptions

private def status (graph : Checked) (root : String) (checks : EntryChecks graph root) (temporary shared : Bool) : JsonOutput.Value :=
  match Reference.OctetLifetime.certify graph, checks.tree with
  | .ok _, some (.ok t) =>
    let via := match t with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
    accepted (graph.procs.any (·.decl.nativeLeaf.isSome)) temporary shared via
  | .error e, _ | _, some (.error e) => unsupported graph e.procedure e.pc e.reason
  | _, _ => unsupported graph root none "missing typed frame proof for octet storage"

def octetLoans (graph : Checked) (root : String) (checks : EntryChecks graph root) :=
  let temporary := graph.procs.any Reference.OctetLifetime.uses
  let shared := graph.procs.any fun q => q.code.any fun ins => ins matches .step (.host (.shareBytes ..)) ..
  if temporary || shared then [("octetLoans",status graph root checks temporary shared)] else []

end Vive.Compiler.Coverage
