-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Values
import ViveProofs.Diagnostics.Signatures.ByteMap
import Vive.Core.Check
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

private theorem map_ok {spec : MapSpec}
    (ok : (pure {(spec.elaborate name file site private_) with sourceName := authored} : Result Proc) = .ok out) :
    NoFaultSite out := by
  cases Except.ok.inj ok
  exact mapped spec name file site private_

theorem input (ok : Admission.expandInput concrete d = .ok out) : Retains d out ∨ NoFaultSite out := by
  unfold Admission.expandInput at ok
  cases concrete <;> simp only [Bool.false_eq_true,↓reduceIte] at ok
  all_goals
    repeat' first
      | exact .inl (core ok (.same ⟨rfl,rfl,rfl⟩ rfl))
      | exact .inr (map_ok ok)
      | cases Except.ok.inj ok; exact .inl (.same ⟨rfl,rfl,rfl⟩ rfl)
      | split at ok

theorem expanded (run : ps.mapM (Admission.expandInput concrete) = .ok ds) : Links ps ds := by
  intro d mem
  obtain ⟨source,parent,ok⟩ := Result.mapM_produced run mem
  cases input ok with
  | inl kept => exact .derived source parent kept
  | inr made => exact .ordinary made

end ViveProofs.Diagnostics.Signatures
