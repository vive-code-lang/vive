-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import Vive.Core.ScalarForwarding
import Vive.Core.Optimize.CallIndexProof
namespace ViveProofs.Packages
open Vive.Core Vive.Core.Reference Vive.Compiler.Package

private theorem retained_scalar {p : Checked} {n : String} {q : CheckedProc} {i : Nat} {slot : Slot}
    (found : p.procs.find? (·.decl.name == n) = some q)
    (unique : ∀ x ∈ p.procs, x.decl.name = n → x = q)
    (native : q.decl.nativeLeaf = none)
    (arg : q.decl.args[i]? = some slot) (scalar : slot.ty.isScalar)
    (hit : i ∈ (InputPlan.analyze p).getD n []) :
    (n,i) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p) := by
  have ordinary (x : CheckedProc) (member : x ∈ p.procs) (same : x.decl.name = n) :
      x.decl.nativeLeaf = none ∧ ∀ s, x.decl.args[i]? = some s → s.sharedReferenceInput = false := by
    rw [unique x member same, native, arg]
    unfold Ty.isScalar at scalar
    split at scalar <;> simp_all [Slot.sharedReferenceInput]
  exact (InputPlan.body_input hit ordinary).resolve_left (ByteInputs.excludes_scalar found arg scalar)

/-- Every additional grant preserves value and occupancy throughout the reference history. -/
theorem additional_permission {p : Checked} {n : String} {q : CheckedProc} {i : Nat}
    (found : p.procs.find? (·.decl.name == n) = some q)
    (unique : ∀ x ∈ p.procs, x.decl.name = n → x = q)
    (granted : i ∈ scalarPermissions p q ((InputPlan.analyze p).getD n []))
    (extra : i ∉ scalarPermissions p q)
    (path : History p policy q start pc s) : s[i]? = start[i]? := by
  simp [scalarPermissions,List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?] at granted extra
  obtain ⟨slot,arg,⟨live,scalar⟩,fast | ordinary⟩ := granted
  · obtain ⟨⟨⟨_,native⟩,member⟩,_⟩ := fast
    exact ScalarInputs.planFormal_slot found (retained_scalar found unique native arg scalar member) path
  · simp [extra slot arg live scalar] at ordinary
end ViveProofs.Packages
