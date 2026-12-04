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

private def released (program : Option C.Resources.Threaded.Program) :=
  let walker := program.isSome
  let boxes := program.any (fun p => p.loops.any fun s => s.mode.isCell)
  let boxProof := if boxes then ["Vive.C.Resources.Threaded.recovered"] else []
  let boxClaim := if boxes then
    ["A boxed caller recovers the same pointer bits and ticket, including packed low bits and the second-word encoding"]
    else []
  let boxPremise := if boxes then
    ["Box links use eight-byte pointer alignment and a 64-bit uintptr_t preserving the original aligned pointer on conversion back"]
    else []
  let ns := "ViveProofs.ABI.Resources."
  let complete := if walker then
    ["of_inspection","Threaded.File.walker","Threaded.File.restoration","Threaded.File.terminates","Threaded.File.steps",
     "Threaded.File.disposes","RepresentsIn.inventory"]
    else ["of_selection","File.steps","File.disposes","Represents.inventory"]
  let proofs := ["File.emission","File.declarations","File.runtime_type","branch","snapshot_at","applied_once"]
  let continuation := if walker then
    ["All internal jumps preserve their parent link and ticket. The return reconstructs the original parent frame, allocation, index and label",
     "The recursive walker terminates on any represented finite tree, recording the same releases at every sufficient nesting depth"]
    else []
  let geometry := if walker then
    ["The target permits recovering a containing element via its actual offsetof and subtracting its in-bounds array index. Suspended descriptors occupy distinct live locations"]
    else []
  proved (boxProof ++ (proofs ++ complete).map (ns ++ ·))
  (boxClaim ++ continuation ++ ["Every destructor selected by the native layout has its ordered body in the issued unit and a matching type in the unit or linked header",
   "Only the active tag or non-null payload arm contributes releases, in reverse declaration or live index order. Each backing allocation is released after its live children",
   "The backing snapshot at release retains every vacant slot, cursor gap and spare cell. Dropped owners have a null data pointer and zero length",
   "The resulting allocation ledger agrees with Reference.release. A separated input inventory returns each owner receipt once and the full capacity"])
  (boxPremise ++ geometry ++ ["Represented initialized values, live independently owned allocations, valid store extents and occupancy, and a ledger matching the Reference",
   "The owner and storage readers accept the supplied 64-bit runtime header and selected observation profile",
   "The target implements the declared object layouts. The free hook consumes its pointer. Every accessed cell has its declared type and address"])

private def summary (name : String) (items : List (Attempt r l law)) (walker : Option C.Resources.Threaded.Program) : Value :=
  let failure := items.findSome? fun item =>
    match item.checked with
    | .ok _ => none
    | .error why => some (l.layout.dropName item.ty ++ " (" ++ item.ty.spelling ++ "): " ++ why)
  let status := failure.elim (released walker) (unsupported l.graph name none)
  let sizes := counted status [("selected",encode items.length),("verified",encode (items.countP (·.checked.isOk)))]
  withField sizes "destructors" (.array (items.map typeInfo))

private def report (l : Native.Lowering) (name : String) (product : C.Export) : Value :=
  let r := C.Resources.read product.unit.declarations
  if let some im := Native.Resources.Threaded.read r l.graph.records l.layout then
    let items := Rendered.Resources.inspectAllWith (law := Rendered.Resources.recursive) (l := l) (Native.Resources.Threaded.check im)
    withField (summary name items (some im.program)) "walker" (object [
      ("symbol",encode im.program.name),
      ("body",object [("section",encode im.location.block),("ordinal",encode im.location.ordinal)]),
      ("entries",encode im.program.loops.length),("sites",encode im.program.sites.length)])
  else summary name (inspectAll r l) none

def renderedDestruction (graph : Checked) (name : String) (units : Products) : Option Value := do
  if let .ok trial := units.lowering.get then guard (!(selection trial).isEmpty)
  let product ← units.external.get.toOption
  let entry ← (publicRequest.prepare graph name).toOption
  guard (!(selection entry.lowering).isEmpty)
  return report entry.lowering name product

end Vive.Compiler.Coverage
