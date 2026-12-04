-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Deferred

/-! A command in either container namespace passes the scalar
    and word dispatchers and reaches the storage resolver. -/
namespace ViveProofs.CoreSyntax.StorageOp.Container
open Vive.Core.Check (resolveOp resolveOrdinaryOp resolveKeyOrWordOp resolveWordOp resolveStorageOp)

theorem ordinary (h : Container k) :
    resolveOp p s (k::xs) = resolveOrdinaryOp p s (k::xs) := h.direct.ordinary

theorem memory (h : Container k) :
    resolveOrdinaryOp p s (k::xs) = resolveWordOp p s (k::xs) := by
  rw [Deferred.keys (.inl h)]
  delta resolveKeyOrWordOp
  delta resolveKeyOrWordOp.match_1
  dsimp only
  repeat' rw [dif_neg (h.avoids (by decide))]

theorem words (h : Container k) :
    resolveWordOp p s (k::xs) = resolveStorageOp p.records s (k::xs) := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · unfold resolveWordOp
    dsimp only
    rw [h.cmp]
  · unfold resolveWordOp
    dsimp only
    rw [h.binary]
  · rfl
  · unfold resolveWordOp
    dsimp only
    split
    · exact (h.selection _ (by assumption)).elim
    · rfl
  · rfl

theorem resolve (h : Container k) : resolveOp p s (k::xs) = resolveStorageOp p.records s (k::xs) :=
  h.ordinary.trans (h.memory.trans h.words)

end ViveProofs.CoreSyntax.StorageOp.Container
