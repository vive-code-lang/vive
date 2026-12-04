-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Resources
import Vive.Compiler.Coverage.Public

/-! Per-helper provenance and release semantics for the exact
destructor set of an issued default public export. -/
namespace Vive.Compiler.Coverage

open Core ProofReport
open JsonOutput (Value encode object)
open Rendered.Resources (Attempt selection inspectAll)
open C.Resources (Registry)

private def typeInfo (item : Attempt r l law) : Value :=
  let body := (r.find? (l.layout.dropName item.ty)).map fun (_,loc) =>
    object [("section",encode loc.block),("ordinal",encode loc.ordinal)]
  object [("type",encode item.ty.spelling),("cType",encode (l.layout.ctype item.ty)),("symbol",encode (l.layout.dropName item.ty)),
    ("body",body.getD .null),("status",encode (if item.checked.isOk then "proved" else "unsupported"))]

private inductive StorageMethod where
  | ordinary | aligned | runs

private def released (program : Option C.Resources.Threaded.Program) (storage : StorageMethod) :=
  let aligned := storage matches .aligned
  let runs := storage matches .runs
  let walker := program.isSome
  let boxes := program.any (fun p => p.loops.any fun s => s.mode.isCell)
  let boxProof := if boxes then ["Vive.C.Resources.Threaded.recovered"] else []
  let boxClaim := if boxes then
    ["A boxed caller recovers the same pointer bits and ticket, including packed low bits and the second-word encoding"]
    else []
  let boxPremise := if boxes then
    ["Box links use eight-byte pointer alignment and a 64-bit uintptr_t preserving the original aligned pointer on conversion back"]
    else []
  let alignmentProofs := if aligned then ["Vive.C.Resources.Aligned.location","Vive.C.Resources.Aligned.placement","Vive.C.Resources.Aligned.original","Vive.C.Resources.Aligned.restored_bytes"] else []
  let alignmentClaim := if aligned then
    ["The non-null object deallocation receives its declared sizeof and alignment and the original capacity, including the extra occupancy byte per sparse cell",
     "The free hook receives the allocation table’s original backing pointer after restoring a saved base for an over-aligned payload. A null payload skips the hook"]
    else []
  let alignmentAssumptions := if aligned then
    ["The supplied host_owned_storage.h matches the object and container helpers. Every live allocation came from the selected object allocator and retains its saved base",
     "The supplied sizeof, power-of-two alignment and max_align_t match the C layout. Pointer representations survive copying through the eight bytes preceding an over-aligned payload"]
    else []
  let runProofs := if runs then ["Vive.C.Resources.Runs.within","Vive.C.Resources.Runs.select","Vive.C.Resources.Runs.linked_write"] else []
  let runClaim := if runs then
    ["The occupancy predicate reads the original flags or sorted compressed intervals, in either byte order. After the writer places each endpoint in the metadata area, the reader selects precisely their union"]
    else []
  let runAssumptions := if runs then
    ["The linked occupancy helpers pass the header reader. Nonempty slots supply stable flag bytes or at most three sorted interval pairs at the used pointer, with a matching size_t byte order"]
    else []
  let ns := "ViveProofs.ABI.Resources."
  let complete := if walker then
    ["of_inspection","Threaded.File.walker","Threaded.File.restoration","Threaded.File.terminates","Threaded.File.steps",
     "Threaded.File.disposes","RepresentsIn.inventory"]
    else if runs then ["Runs.of_selection","Runs.File.steps","Runs.File.disposes","Represents.inventory"]
    else if aligned then ["Aligned.of_selection","Aligned.File.steps","Aligned.File.disposes","Represents.inventory"]
    else ["of_selection","File.steps","File.disposes","Represents.inventory"]
  let proofs := ["File.emission","File.declarations","File.runtime_type","branch","snapshot_at","applied_once"]
  let continuation := if walker then
    ["All internal jumps preserve their parent link and ticket. The return reconstructs the original parent frame, allocation, index and label",
     "The recursive walker terminates on any represented finite tree, recording the same releases at every sufficient nesting depth"]
    else []
  let geometry := if walker then
    ["The target permits recovering a containing element via its actual offsetof and subtracting its in-bounds array index. Suspended descriptors occupy distinct live locations"]
    else []
  proved (runProofs ++ alignmentProofs ++ boxProof ++ (proofs ++ complete).map (ns ++ ·))
  (runClaim ++ alignmentClaim ++ boxClaim ++ continuation ++ ["Every destructor selected by the native layout has its ordered body in the issued unit and a matching type in the unit or linked header",
   "Only the active tag or non-null payload arm contributes releases, in reverse declaration or live index order. Each backing allocation is released after its live children",
   "The backing snapshot at release retains every vacant slot, cursor gap and spare cell. Dropped owners have a null data pointer and zero length",
   "The resulting allocation ledger agrees with Reference.release. A separated input inventory returns each owner receipt once and the full capacity"])
  (runAssumptions ++ alignmentAssumptions ++ boxPremise ++ geometry ++ ["Represented initialized values, live independently owned allocations, valid store extents and occupancy, and a ledger matching the Reference",
   "The owner and storage readers accept the supplied 64-bit runtime header and selected observation profile",
   "The target implements the declared object layouts. The free hook consumes its pointer. Every accessed cell has its declared type and address"])

private def summary (name : String) (items : List (Attempt r l law)) (walker : Option C.Resources.Threaded.Program) (method : StorageMethod := .ordinary) : Value :=
  let failure := items.findSome? fun item =>
    match item.checked with
    | .ok _ => none
    | .error why => some (l.layout.dropName item.ty ++ " (" ++ item.ty.spelling ++ "): " ++ why)
  let status := failure.elim (released walker method) (unsupported l.graph name none)
  let sizes := counted status [("selected",encode items.length),("verified",encode (items.countP (·.checked.isOk)))]
  withField sizes "destructors" (.array (items.map typeInfo))

private def objects? (r : Registry) (l : Native.Lowering) (name : String) :=
  (C.Resources.Aligned.profiles r).findSome? fun p =>
    let items := Rendered.Resources.inspectAllWith (Rendered.Resources.aligned p r l)
    if items.all (·.checked.isOk) then
      some (withField (summary name items none .aligned) "objectAllocator" (object [
        ("element",encode p.element),("container",encode p.container.kind.cType)]))
    else none

private def report (l : Native.Lowering) (name : String) (product : C.Export) : Value :=
  let r := C.Resources.read product.unit.declarations
  if let some im := Native.Resources.Threaded.read r l.graph.records l.layout then
    let items := Rendered.Resources.inspectAllWith (law := Rendered.Resources.recursive) (l := l) (Native.Resources.Threaded.check im)
    withField (summary name items (some im.program)) "walker" (object [
      ("symbol",encode im.program.name),
      ("body",object [("section",encode im.location.block),("ordinal",encode im.location.ordinal)]),
      ("entries",encode im.program.loops.length),("sites",encode im.program.sites.length)])
  else if let some result := objects? r l name then result
  else if C.Resources.Runs.used r then
    let items := Rendered.Resources.inspectAllWith (Rendered.Resources.sparse r l)
    withField (summary name items none .runs) "occupancy" (encode "runs")
  else summary name (inspectAll r l) none

def renderedDestruction (graph : Checked) (name : String) (units : Products) : Option Value := do
  if let .ok trial := units.lowering.get then guard (!(selection trial).isEmpty)
  let product ← units.external.get.toOption
  let entry ← (publicRequest.prepare graph name).toOption
  guard (!(selection entry.lowering).isEmpty)
  return report entry.lowering name product

end Vive.Compiler.Coverage
