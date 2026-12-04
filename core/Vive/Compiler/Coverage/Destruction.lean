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

private def typeInfo (item : Attempt r l) : Value :=
  let body := (r.find? (l.layout.dropName item.ty)).map fun (_,loc) =>
    object [("section",encode loc.block),("ordinal",encode loc.ordinal)]
  object [("type",encode item.ty.spelling),("cType",encode (l.layout.ctype item.ty)),("symbol",encode (l.layout.dropName item.ty)),
    ("body",body.getD .null),("status",encode (if item.checked.isOk then "proved" else "unsupported"))]

private def released := proved
  ["ViveProofs.ABI.Resources.of_selection","ViveProofs.ABI.Resources.File.emission","ViveProofs.ABI.Resources.File.declarations",
   "ViveProofs.ABI.Resources.File.runtime_type","ViveProofs.ABI.Resources.File.steps","ViveProofs.ABI.Resources.branch","ViveProofs.ABI.Resources.snapshot_at",
   "ViveProofs.ABI.Resources.File.disposes","ViveProofs.ABI.Resources.Represents.inventory","ViveProofs.ABI.Resources.applied_once"]
  ["Every destructor selected by the native layout has its ordered body in the issued unit and a matching type in the unit or linked header",
   "Only the active tagged arm contributes releases, in reverse declaration or live index order. Each backing allocation is released after its live children",
   "The backing snapshot at release retains every vacant slot, cursor gap and spare cell. Dropped owners have a null data pointer and zero length",
   "The resulting allocation ledger agrees with Reference.release. A separated input inventory returns each owner receipt once and the full capacity"]
  ["Represented initialized values, live independently owned allocations, valid store extents and occupancy, and a ledger matching the Reference",
   "The owner and storage readers accept the supplied 64-bit runtime header and selected observation profile",
   "The target implements the declared object layouts. The free hook consumes its pointer. Every accessed cell has its declared type and address"]

private def report (l : Native.Lowering) (name : String) (product : C.Export) : Value :=
  let r := C.Resources.read product.unit.declarations
  let items := inspectAll r l
  let failure := items.findSome? fun item =>
    match item.checked with
    | .ok _ => none
    | .error why => some (l.layout.dropName item.ty ++ " (" ++ item.ty.spelling ++ "): " ++ why)
  let status := failure.elim released (unsupported l.graph name none)
  let sizes := counted status [("selected",encode items.length),("verified",encode (items.countP (·.checked.isOk)))]
  withField sizes "destructors" (.array (items.map typeInfo))

def renderedDestruction (graph : Checked) (name : String) (units : Products) : Option Value := do
  let trial ← units.lowering.get.toOption
  guard (!(selection trial).isEmpty)
  let product ← units.external.get.toOption
  let entry ← (publicRequest.prepare graph name).toOption
  guard (!(selection entry.lowering).isEmpty)
  return report entry.lowering name product

end Vive.Compiler.Coverage
