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

private def checkBody [Measure] (p : Checked) (q : CheckedProc) : Certification.Result (PLift (Body p q)) := do
  if provider : native p q then
    if localOK : q.decl.locals.all (initialMatches p) then
      let ids := selected p q
      let t := propagate p q ids
      if entry : Allows ids (inputs q) (roots (here t 0)) then
        let sites ← Certification.indices (P := fun pc : Fin q.code.size => inspect p q t ids pc q.code[pc]) fun pc => do
          let ins := q.code[pc]
          if ok : inspect p q t ids pc ins then return ⟨ok⟩
          throw ⟨q.decl.name,some pc,reason p q (here t pc) ins⟩
        return ⟨provider,localOK,entry,sites.down⟩
      throw ⟨"",none,"unresolved byte origins at frame entry"⟩
    throw ⟨q.decl.name,none,"initial descriptor has an incompatible slot or literal extent"⟩
  throw ⟨q.decl.name,none,"provider may stage a new byte descriptor"⟩

def withLoans [Measure] (p : Checked) (loans : OctetLifetime.Covers p) : Certification.Result (PLift (Plan p)) := do
  let origins ← Certification.all (checkBody p) p.procs
  return ⟨origins.down,loans⟩

def certify [Measure] (p : Checked) : Certification.Result (PLift (Plan p)) := do
  withLoans p (← OctetLifetime.certify p).down

abbrev PhysicalPlan (p : Checked) := @Plan Measure.bytes p

def certifyPhysical (p : Checked) : Certification.Result (PLift (PhysicalPlan p)) := @certify Measure.bytes p

end Vive.Core.Reference.ByteOrigin
