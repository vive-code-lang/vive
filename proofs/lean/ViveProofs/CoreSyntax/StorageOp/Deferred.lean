-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Conv.Delta
import ViveProofs.CoreSyntax.StorageOp.Container
import ViveProofs.CoreSyntax.SystemOp.Command

/-! Opcodes handled after the ordinary resolver's explicit cases.
    Some denote containers, others denote keys or word operations. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core.Check (resolveOp resolveOrdinaryOp resolveKeyOrWordOp)

def late := SystemOp.binaries ++ SystemOp.comparisons ++
  ["mulhi","select.nz","select.eq","select.lt","select.le","ref.hash","ref.eq","ref.cmp","value.hash","value.eq","value.cmp"]

def Deferred (key : String) := Container key ∨ key ∈ late

instance : Decidable (Deferred k) := by unfold Deferred; infer_instance

theorem Deferred.avoids (h : Deferred k) (bad : ¬Deferred name) : k ≠ name := fun eq => bad (eq ▸ h)

theorem Deferred.direct (h : Deferred k) : Direct k := by
  have all : ∀ k ∈ late, Direct k := by decide
  exact h.elim Container.direct (all _)

/-- Expose the outer matcher without depending on its generated name. -/
scoped elab "unfold_head" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  Lean.Elab.Tactic.Conv.changeLhs (← Lean.Meta.deltaExpand lhs (fun name => lhs.getAppFn.isConstOf name))

/-- Expose the selected reader and then its token matcher. -/
macro "expose_reader" : conv => `(conv| (unfold_head; zeta; unfold_head))

theorem Deferred.keys (h : Deferred k) :
    resolveOrdinaryOp p s (k::xs) = resolveKeyOrWordOp p s (k::xs) := by
  unfold resolveOrdinaryOp
  split
  all_goals try rfl
  all_goals conv => lhs; expose_reader
  all_goals dsimp only
  all_goals repeat' rw [dif_neg (h.avoids (by decide))]

theorem Deferred.reader (h : Deferred k) : resolveOp p s (k::xs) = resolveKeyOrWordOp p s (k::xs) :=
  h.direct.ordinary.trans h.keys

end ViveProofs.CoreSyntax.StorageOp
