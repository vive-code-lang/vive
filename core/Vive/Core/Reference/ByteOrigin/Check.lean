-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Analysis
import Vive.Core.Reference.OctetLifetime.Check

namespace Vive.Core.Reference.ByteOrigin

private def reason [Measure] (p : Checked) (q : CheckedProc) (row : Row) : Instr → String
  | .ret _ => "a returned byte descriptor has an unresolved argument origin"
  | .step op .. =>
    if Measure.physical && !dimensions p q op then "the object instruction has an incompatible field layout or slot stride"
    else match (uses op).find? (fun i => (roots row i).contains .unresolved) with
      | some i => s!"unresolved backing for byte descriptors in '{q.decl.slots[i]!.name}'"
      | none => "unresolved transfer of byte descriptors through this instruction"
  | _ => "unresolved transfer of byte descriptors on this edge"

def certify [Measure] (p : Checked) : Certification.Result (PLift (Plan p)) := do
  let loans ← OctetLifetime.certify p
  if proof : Covers p then return ⟨⟨proof,loans.down⟩⟩
  for q in p.procs do
    unless native p q do throw ⟨q.decl.name,none,"provider may stage a new byte descriptor"⟩
    unless q.decl.locals.all (initialMatches p) do throw ⟨q.decl.name,none,"initial descriptor has an incompatible slot or literal extent"⟩
    let t := analyze p q
    for pc in [:q.code.size] do
      let op := q.code[pc]!
      unless inspect p q t pc op do throw ⟨q.decl.name,some pc,reason p q (here t pc) op⟩
  throw ⟨"",none,"unresolved byte origins at frame entry"⟩

abbrev PhysicalPlan (p : Checked) := @Plan Measure.bytes p

def certifyPhysical (p : Checked) : Certification.Result (PLift (PhysicalPlan p)) := @certify Measure.bytes p

end Vive.Core.Reference.ByteOrigin
