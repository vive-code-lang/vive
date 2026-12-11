-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Resident
import ViveProofs.Diagnostics.Signatures.SliceLines
import ViveProofs.Diagnostics.Signatures.Values

/-! Lowering an exclusive child signature preserves its worker and emits ordinary wrappers. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

def Wrappers (d : Proc) (ws : List Proc) := ∀ w ∈ ws, Attached d w

private theorem carried (inputs : BoundInputs w v) (before : Retains d w) : Retains d v := by
  cases inputs with
  | same => exact before
  | copied run => exact before.trans (newInputs run)

theorem generated (ok : lowerProc records scope ids targets n pairs bound d = .ok g) :
    Retains d g.worker ∧ Wrappers d g.wrappers := by
  cases group_origin ok with
  | ordinary _ read => exact ⟨.carried ⟨rfl,rfl,rfl⟩ (rewritten read),by simp [Wrappers]⟩
  | child _ _ read inputs =>
    have kept := carried (d:=d) inputs (.carried ⟨rfl,rfl,rfl⟩ (rewritten read))
    refine ⟨⟨kept.header,kept.positions⟩,?_⟩
    exact List.forall_mem_map.mpr (fun _ _ => attached_wrapper _ _)

theorem group (ok : lowerProc records scope ids targets n pairs bound d = .ok g) :
    Retains d g.worker ∧ g.wrappers.all wide :=
  ⟨(generated ok).1,List.all_eq_true.mpr (fun w m => ((generated ok).2 w m).wide)⟩

end ViveProofs.Diagnostics.Signatures
