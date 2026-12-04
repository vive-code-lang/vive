-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Container
import Lean.Elab.Tactic.Conv.Delta

/-! A command in either container namespace passes the scalar
    and word dispatchers and reaches the storage resolver. -/
namespace ViveProofs.CoreSyntax.StorageOp.Container
open Vive.Core.Check (resolveOp resolveOrdinaryOp resolveKeyOrWordOp resolveWordOp resolveStorageOp)

theorem ordinary (h : Container k) :
    resolveOp p s (k::xs) = resolveOrdinaryOp p s (k::xs) := by
  cases xs <;> simp only [resolveOp,h.integer,h.lane,h.float,h.library,h.bank,List.headD_cons,Bool.and_false,Bool.false_eq_true,↓reduceIte,pure_bind]

/-- Expose the outer matcher without depending on its generated name. -/
local elab "unfold_head" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  Lean.Elab.Tactic.Conv.changeLhs (← Lean.Meta.deltaExpand lhs (fun name => lhs.getAppFn.isConstOf name))

theorem memory (h : Container k) :
    resolveOrdinaryOp p s (k::xs) = resolveWordOp p s (k::xs) := by
  conv => lhs; delta resolveOrdinaryOp; zeta; unfold_head
  dsimp only
  repeat' rw [dif_neg (h.avoids (by decide))]
  conv => lhs; delta resolveKeyOrWordOp; zeta; unfold_head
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
