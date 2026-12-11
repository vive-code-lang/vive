-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import ViveProofs.Diagnostics.Signatures.Values
import ViveProofs.Diagnostics.Signatures.ByteMap
import Vive.Core.Check.Inputs
import Vive.Core.Result.Lists

/-! The first admission step processes staged outputs, value inputs and canonical byte maps. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

private theorem core {base : Proc} (ok : atSource loc (ValueInputs.expand d) = .ok out) (input : Retains base d) :
    Retains base out := by
  apply input.trans
  apply values
  cases h : ValueInputs.expand d <;> simp [atSource,h,Except.mapError] at ok
  rw [ok]

private theorem rechecked (ok : atSource loc (ValueInputs.recheck d) = .ok out) : Retains d out := by
  have read : ValueInputs.recheck d = .ok out := Result.of_mapError ok
  unfold ValueInputs.recheck at read
  split at read
  · exact staged read
  · exact values read

private theorem map_ok {spec : MapSpec} (d : Proc)
    (ok : (pure {(spec.elaborate d.name d.origin d.location d.isPrivate) with sourceName := d.sourceName} : Result Proc) = .ok out) :
    Retains d out := by
  cases Except.ok.inj ok
  exact mappedSource spec d

theorem retainedInput (ok : Admission.expandInput concrete d = .ok out) : Retains d out := by
  unfold Admission.expandInput at ok
  cases concrete <;> simp only [Bool.false_eq_true,↓reduceIte] at ok
  all_goals
    repeat' first
      | exact core ok (.same ⟨rfl,rfl,rfl⟩ rfl)
      | exact rechecked ok
      | exact map_ok d ok
      | cases Except.ok.inj ok; exact .same ⟨rfl,rfl,rfl⟩ rfl
      | split at ok

theorem input (ok : Admission.expandInput concrete d = .ok out) : Retains d out ∨ NoFaultSite out :=
  .inl (retainedInput ok)

theorem expansion (run : ps.mapM (Admission.expandInput concrete) = .ok ds) : Inventory ps imports ds := by
  intro d mem
  obtain ⟨source,parent,ok⟩ := Result.mapM_produced run mem
  exact .retained source parent (retainedInput ok)

theorem expanded (run : ps.mapM (Admission.expandInput concrete) = .ok ds) : Links ps ds :=
  (expansion (imports := []) run).links

end ViveProofs.Diagnostics.Signatures
