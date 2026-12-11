-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Check
import Vive.Core.Reference.ObjectCodec.Schema
import Vive.Core.Typing.Operands

namespace Vive.Core.Reference.ObjectCodec

def encoded : Instr → Bool
  | .step (.object (.read ..)) .. | .step (.object (.write ..)) .. | .step (.object (.project ..)) .. => true
  | _ => false

def types (p : Checked) (q : CheckedProc) := Typing.env p q.decl default

def format (p : Checked) (q : CheckedProc) : Instr → Bool
  | .step (.object (.read _ _ _ s)) .. => aligned s
  | .step (.object (.project d a idx pr)) .. => aligned pr.parent && decide (Typing.Object (types p q) (.project d a idx pr))
  | .step (.object (.write _ _ src s)) .. =>
    aligned s && concrete s && ObjectShape.describes p.records s (Check.slotAt q.decl src).ty
  | _ => true

/-- The input check inspects only the layouts and declared source
    types in the lowered instructions. -/
def formats (p : Checked) := p.procs.all (fun q => q.code.all (format p q))

def checkFormats (p : Checked) : Certification.Result (PLift (formats p = true)) := do
  let bodies ← Certification.all (P := fun q : CheckedProc => q.code.all (format p q)) (xs := p.procs) fun q => do
    let sites ← Certification.indices (P := fun pc : Fin q.code.size => format p q q.code[pc]) fun pc => do
      if ok : format p q q.code[pc] then return ⟨ok⟩
      throw ⟨q.decl.name,some pc,"object codec has an invalid layout or an unresolved source type"⟩
    return ⟨Array.all_eq_true.mpr fun i inside => sites.down ⟨i,inside⟩⟩
  return ⟨List.all_eq_true.mpr bodies.down⟩

structure Plan (p : Checked) : Prop where
  views : ByteOrigin.PhysicalPlan p
  layouts : formats p

def withViews (p : Checked) (views : ByteOrigin.PhysicalPlan p) : Certification.Result (PLift (Plan p)) := do
  let layouts ← checkFormats p
  return ⟨views,layouts.down⟩

def certify (p : Checked) : Certification.Result (PLift (Plan p)) := do
  withViews p (← ByteOrigin.certifyPhysical p).down

end Vive.Core.Reference.ObjectCodec
