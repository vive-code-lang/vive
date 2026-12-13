-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Provider
import Vive.Core.ExclusiveSlices.Parameters

/-! When no leading argument is an exclusive child, the primary
    procedure keeps its frame while its body can call newly
    generated slice workers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core ExclusiveSlices

private theorem primary (empty : NoChildren d) (hit : lowerProc rs scope ids edits n pairs bound d = .ok group) :
    Same d group.worker := by
  obtain ⟨_,map,rfl⟩ := ordinary_group hit empty
  refine ⟨rfl,fun quiet => idle_rows map ?_⟩
  intro ln mem
  rw [Early.idle (quiet.limbs _ mem)]; rfl

theorem slices (m : d ∈ p.procs) (empty : NoChildren d)
    (hit : lower p hs ext name replay templates = .ok (q,ws,owner,residents)) : Retained d q.procs := by
  refine (emission hit).primary m (fun _ => ⟨rfl,fun _ => rfl⟩) ?_
  exact fun made => primary empty made

end ViveProofs.CoreSyntax.StorageOp.Bound
