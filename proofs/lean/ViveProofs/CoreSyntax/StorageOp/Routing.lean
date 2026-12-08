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
  conv => lhs; delta resolveKeyOrWordOp; zeta; unfold_head
  dsimp only
  repeat' rw [dif_neg (h.avoids (by decide))]

theorem words (h : Container k) :
    resolveWordOp p s (k::xs) = resolveStorageOp p.records s (k::xs) := by
  unfold resolveWordOp
  dsimp only
  split
  all_goals try (rename_i eq; have := (List.cons.inj eq).1; subst k)
  · exact (h.avoids (name:="select.nz") (by decide) rfl).elim
  · split
    · exact (h.selection _ (by assumption)).elim
    · rfl
  · rw [h.binary]
  · rw [h.cmp]
  · rfl

theorem resolve (h : Container k) : resolveOp p s (k::xs) = resolveStorageOp p.records s (k::xs) :=
  h.ordinary.trans (h.memory.trans h.words)

end ViveProofs.CoreSyntax.StorageOp.Container
