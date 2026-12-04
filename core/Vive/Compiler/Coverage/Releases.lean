-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Destruction
import Vive.Compiler.Rendered.Releases.Inspect

/-! Reports for the issued destructor declarations and the selected
managed drop sites that call them. Both use the same lowering
and parsed declaration registry. -/
namespace Vive.Compiler.Coverage

open Core ProofReport
open JsonOutput (Value encode)
open C.Resources (Registry)
open Native.Resources.Sites (Site applicable)
open Rendered.Releases (inventory validateWith)

private def released :=
  let ns := "ViveProofs.ABI.Resources.Sites."
  proved (["Vive.Core.Native.Resources.Sites.selected","Vive.Core.Optimizer.DeadEdge.Plan.absent"] ++
    ["of_validation","File.captures","Prepared.provenance","Prepared.location","Prepared.callee","Prepared.step","Observed.fields"].map (ns ++ ·))
    ["Every reached managed drop in a selected lowered worker has its declared receiver, destructor call and success jump in the active C definition for every service profile",
     "A missing statement can be discharged by proving that no actual worker history reaches its PC",
     "On a live represented receiver the issued statement clears the payload according to its type and advances to the Reference successor. The ordered releases have the same receipts and capacity as Reference.release"]
    ["The worker frame has at least its declared slots. Its live receiver and the typed C place hold corresponding values with valid allocations and an initially matching ledger",
     "The linked 64-bit owner and storage helpers pass their runtime readers. The hook consumes the supplied pointer. The target implements the declared layouts and preserves pointer bits",
     "A recursive value fits the supplied traversal depth with recoverable parent links. An aligned object retains its original allocation and saved base. Encoded sparse stores supply stable occupancy bytes in the selected byte order"]

private def report (r : Registry) (l : Native.Lowering) (product : C.Export) (xs : List (String × List Site)) :=
  let status := match validateWith r l product.unit with
    | .ok _ => released
    | .error h => unsupported l.graph h.procedure h.pc h.reason
  let sites := (xs.map (·.2.length)).sum
  let sizes := counted status [("sites",encode sites),("workers",encode xs.length),("profiles",encode C.Service.Profile.all.length)]
  withField sizes "stage" (encode "lowered")

private abbrev Resources := {rows : List (String × Value) // rows.lookup "sourceProgram" = none}

private def reports (graph : Checked) (name : String) (units : Products) : Option Resources := do
  if let .ok trial := units.lowering.get then
    guard (!(Rendered.Resources.selection trial).isEmpty || applicable trial.graph)
  let product ← units.external.get.toOption
  let entry ← (publicRequest.prepare graph name).toOption
  let l := entry.lowering
  let r := C.Resources.read product.unit.declarations
  let helpers : Resources := if (Rendered.Resources.selection l).isEmpty then ⟨[],rfl⟩ else
    ⟨[("renderedDestruction",destructorReport r l name)],rfl⟩
  if !applicable l.graph then return helpers
  let xs := inventory l
  if xs.isEmpty then return helpers
  return ⟨helpers.val ++ [("renderedRelease",report r l product xs)], by rw [List.lookup_append,helpers.property]; rfl⟩

def resourceReports (graph : Checked) (name : String) (units : Products) := ((reports graph name units).getD ⟨[],rfl⟩).val

theorem resourceReports_no_sourceProgram (g name units) :
    (resourceReports g name units).lookup "sourceProgram" = none :=
  ((reports g name units).getD ⟨[],rfl⟩).property

end Vive.Compiler.Coverage
