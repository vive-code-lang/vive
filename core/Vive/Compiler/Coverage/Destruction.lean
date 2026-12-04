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
   "ViveProofs.ABI.Resources.File.disposes","ViveProofs.ABI.Resources.Represents.inventory"]
  ["Every destructor selected by the native layout has a matching C declaration and an ordered body in the issued unit",
   "Each typed owner descriptor is cleared. The ordered free arguments match the original owners in reverse field or element order",
   "The resulting allocation ledger has the same release order and held capacity as Reference.release"]
  ["Represented values with initialized words, live independently owned buffers, and an input ledger matching the Reference",
   "The owner helper reader accepts the supplied 64-bit runtime header and the selected observation profile",
   "The target implements the declared structure and array layout. The free hook consumes its pointer. All memory accesses refer to valid objects"]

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
