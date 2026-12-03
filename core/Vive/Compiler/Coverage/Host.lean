-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
import Vive.Compiler.Rendered.Host.Profile

namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open Rendered.Host (Artifact Certificate)

private def certificate (a : Artifact p name req output) (im : Rendered.Host.Certificate a)
    (cold : Option Bool := none) : Value :=
  let theorems := ["ViveProofs.ABI.Mapped.Export.declarations","ViveProofs.ABI.Mapped.Export.allows",
    "ViveProofs.ABI.Mapped.Bodies.refusal","ViveProofs.ABI.Mapped.Host.equivalent","ViveProofs.ABI.Mapped.Host.answers_iff",
    "ViveProofs.ABI.Mapped.Host.linked_answers_iff"]
  let variants := if cold.isSome then ["ViveProofs.ABI.Mapped.Host.Profile.answers_iff"] else []
  let theorems := theorems ++ variants
  let (theorems,guarantee,route) := if im.isDirect && cold.getD true then
    (theorems ++ ["ViveProofs.ABI.Mapped.Host.packet_iff"],
     "At every worker budget, runHostObserved and the complete C call agree on refusal and every result word","direct")
  else
    (theorems,"runHostObserved and the complete C call agree on every finite reply, including refusal, allowing different instruction budgets","optimized")
  let profiles := if cold.isSome then ["The selected C worker agrees under both preprocessor profiles"] else []
  let result := proved theorems
    (profiles ++ ["Every reachable host record has the declared member order and types in the C unit and its public header",
     "The public guards admit exactly the declared extents and writable alias policy. Refusal preserves the caller cells",
     guarantee,
     "The original text regions survive the invocation. Omitted index and comparison tests have checked bounds proofs"])
    ["The application lends initialized, correctly typed records and elements representing the supplied host values, with their UTF-8 bytes",
     "64-bit flat pointers, uintmax_t and size_t, a runtime header accepted by Mapped.Host.runtime? for the active C features, and live writable result objects",
     "The C implementation respects the modeled operations, memory layout, preprocessor definitions, memcmp and calling convention. Workers have sufficient stack space"]
  let names := (im.keys.map Prod.snd).eraseDups
  let unit := C.Mapped.Body.parseUnit a.product.unit.definitions
  let blocks := names.foldl (init := 0) fun n sym =>
    n + ((C.Mapped.Body.find unit sym).map (·.blocks.length)).getD 0
  let view := a.result.image.wrapper
  let records := HostView.schema a.graph.records (Native.MappedC.Declarations.types a.proc)
  let profiles := if cold.isSome then [("profiles",encode 2)] else []
  counted (withField result "comparison" (encode route))
    (profiles ++ [("workers",encode names.length), ("blocks",encode blocks), ("records",encode records.length),
     ("inputs",encode view.arity), ("results",encode view.count), ("guards",encode view.checks.sequence.length)])

/-- The ordinary C export of a public entry taking an immutable
host record, typed host slice or text. -/
def renderedHost (input graph : Checked) (q : CheckedProc) (units : Products) : Option Value := do
  let d := q.decl
  guard (!d.isPrivate && !d.isMethod && d.params.isEmpty && d.nativeLeaf.isNone &&
    d.args.any (fun a => a.live && a.ty.isHostBorrow))
  let spec : Rendered.Request := {symbol := "vive_entry"}
  let check := do
    let raw := units.external.get
    if raw.toOption.any (C.Preprocessor.Projection.sensitive ∘ C.Export.unit) then
      let both ← Rendered.Host.Profile.read input d.name spec raw
      return certificate both.hot.artifact both.hot.certificate (some both.cold.certificate.isDirect)
    let a ← Rendered.Host.readArtifact input d.name spec raw
    return certificate a (← Rendered.Host.verify a)
  return match check with
    | .ok evidence => evidence
    | .error gap => unsupported graph d.name none gap

end Vive.Compiler.Coverage
