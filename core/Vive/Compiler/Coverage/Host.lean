-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Products
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Rendered.Host.Profile
import Vive.Compiler.Rendered.Host.Accounts

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open Rendered.Host (Artifact Certificate)

private def claims :=
  ["Every reachable host record has the declared member order and types in the C unit and its public header",
   "The public guards admit exactly the declared extents and writable alias policy. Refusal preserves the caller cells",
   "The original text regions survive the invocation. Omitted index and comparison tests have checked bounds proofs"]

private def premises :=
  ["The application lends initialized, correctly typed records and elements representing the supplied host values, with their UTF-8 bytes",
   "64-bit flat pointers, uintmax_t and size_t, a runtime header accepted by Mapped.Host.runtime? for the active C features, and live writable result objects",
   "The C implementation respects the modeled operations, memory layout, preprocessor definitions, memcmp and calling convention. Workers have sufficient stack space"]

private def declarations := ["ViveProofs.ABI.Mapped.Export.declarations","ViveProofs.ABI.Mapped.Export.allows"]
private def sameBudget := "At every worker budget, runHostObserved and the complete C call agree on refusal and every result word"

private def dimensions (a : Artifact p name req output) (names : List String) (route : String) (report : Value)
    (extra : List (String × Value)) : Value :=
  let unit := C.Mapped.Body.parseUnit a.product.unit.definitions
  let blocks := names.foldl (init := 0) fun n sym =>
    n + ((C.Mapped.Body.find unit sym).map (·.blocks.length)).getD 0
  let view := a.result.image.wrapper
  let records := HostView.schema a.graph.records (Native.MappedC.Declarations.types a.proc)
  counted (withField report "comparison" (encode route))
    (extra ++ [("workers",encode names.length), ("blocks",encode blocks), ("records",encode records.length),
     ("inputs",encode view.arity), ("results",encode view.count), ("guards",encode view.checks.sequence.length)])

private def certificate (a : Artifact p name req output) (im : Rendered.Host.Certificate a)
    (cold : Option Bool := none) : Value :=
  let theorems := declarations ++ ["ViveProofs.ABI.Mapped.Bodies.refusal","ViveProofs.ABI.Mapped.Host.equivalent",
    "ViveProofs.ABI.Mapped.Host.answers_iff","ViveProofs.ABI.Mapped.Host.linked_answers_iff"]
  let (versions,extra,profiles) := if cold.isSome then
    (["ViveProofs.ABI.Mapped.Host.Profile.answers_iff"],[("profiles",encode 2)],
     ["The selected C worker agrees under both preprocessor profiles"])
    else ([],[],[])
  let (theorems,guarantee,route) := if im.isDirect && cold.getD true then
    (theorems ++ ["ViveProofs.ABI.Mapped.Host.packet_iff"],sameBudget,"direct")
  else
    (theorems,"runHostObserved and the complete C call agree on every finite reply, including refusal, allowing different instruction budgets","optimized")
  let result := proved (theorems ++ versions) (claims ++ [guarantee] ++ profiles) premises
  dimensions a (im.keys.map Prod.snd).eraseDups route result extra

private def managed (a : Artifact p name req output) (im : Rendered.Host.Owners.Image a) : Value :=
  let theorems := declarations ++ ["ViveProofs.ABI.Mapped.Owners.preflight","ViveProofs.ABI.Mapped.Owners.correspondence",
    "ViveProofs.ABI.Mapped.Owners.Header.linked","ViveProofs.ABI.Mapped.Owners.linked_packet_iff"]
  let (receipts,once) := if (Rendered.Host.Owners.accounts? im.host.program name).isSome then
    (["ViveProofs.ABI.Mapped.Owners.released_once"],["Each issued identity occurs exactly once in the release stream"])
    else ([],[])
  let result := proved (theorems ++ receipts) (claims ++ once ++ [sameBudget,
    "Each read and forwarded value is initialized within its allocation. Both machines agree on attempts, created owners and release order. Released and issued counts match on return, with zero held elements"])
    (premises ++ ["Mapped.Owners.runtime? accepts the owner helpers and layout in the same header. Reached allocator outcomes match the Reference policy. The allocation-result hook preserves pointer identity, successful allocations provide fresh storage, calloc initializes it, and free releases the supplied allocation"])
  let worker := im.worker.worker.root.worker
  let sites := im.worker.worker.table.filter fun (pc,_) => worker.fetch (C.label pc) matches some (.owner ..)
  dimensions a [worker.name] "direct" result [("ownerSites",encode sites.length)]

/-- The ordinary C export of a public entry taking an immutable
host record, typed host slice or text. -/
def renderedHost (input graph : Checked) (q : CheckedProc) (units : Products) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone &&
    d.args.any (fun a => a.live && a.ty.isHostBorrow))
  let spec := units.request
  let check := do
    let raw := units.external.get
    if raw.toOption.any (C.Preprocessor.Projection.sensitive ∘ C.Export.unit) then
      let both ← Rendered.Host.Profile.read input d.name spec raw
      return certificate both.hot.artifact both.hot.certificate (some both.cold.certificate.isDirect)
    let a ← Rendered.Host.readArtifact input d.name spec raw
    if a.proc.code.any (fun (i : Instr) => i matches .step (Core.Operation.alloc ..) ..) then
      if let .ok image := Rendered.Host.Owners.inspect a then return managed a image
    return certificate a (← Rendered.Host.verify a)
  return match check with
    | .ok evidence => evidence
    | .error gap => unsupported graph d.name none gap

end Vive.Compiler.Coverage
