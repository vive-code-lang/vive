-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Conv.Delta
import ViveProofs.CoreSyntax.StorageOp.Container
import ViveProofs.CoreSyntax.SystemOp.Command

/-! Opcodes handled after the ordinary resolver's explicit cases.
    Some denote containers, others denote keys or word operations. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core.Check (resolveOp resolveOrdinaryOp resolveKeyOp resolveWordOp)

def wordTags := SystemOp.binaries ++ SystemOp.comparisons ++
  ["mulhi","select.nz","select.eq","select.lt","select.le"]

def keyTags := ["ref.hash","ref.eq","ref.cmp","value.hash","value.eq","value.cmp"]

def Deferred (key : String) := Container key ∨ key ∈ wordTags ∨ key ∈ keyTags

instance : Decidable (Deferred k) := by unfold Deferred; infer_instance

theorem Deferred.avoids (h : Deferred k) (bad : ¬Deferred name) : k ≠ name := fun eq => bad (eq ▸ h)

theorem Deferred.direct (h : Deferred k) : Direct k := by
  have word : ∀ k ∈ wordTags, Direct k := by decide
  have key : ∀ k ∈ keyTags, Direct k := by decide
  exact h.elim Container.direct (fun t => t.elim (word _) (key _))

/-- Expose the outer matcher without depending on its generated name. -/
scoped elab "unfold_head" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  Lean.Elab.Tactic.Conv.changeLhs (← Lean.Meta.deltaExpand lhs (fun name => lhs.getAppFn.isConstOf name))

/-- Expose the selected reader and then its token matcher. -/
macro "expose_reader" : conv => `(conv| (unfold_head; zeta; unfold_head))

theorem readWord (w : k ∈ wordTags) :
    resolveOp p s (k::args) = resolveWordOp s (k::args) := by
  have all : ∀ k ∈ wordTags, Vive.Source.StorageOp.group? k = some .word := by decide +kernel
  have h : Deferred k := .inr (.inl w)
  rw [h.direct.ordinary]
  simp only [resolveOrdinaryOp,List.headD_cons,all k w]
  conv => lhs; expose_reader
  dsimp only
  repeat' rw [dif_neg (h.avoids (by decide))]

theorem readKey (t : k ∈ keyTags) :
    resolveOp p s (k::args) = resolveKeyOp p s (k::args) := by
  have all : ∀ k ∈ keyTags, Vive.Source.StorageOp.group? k = some .data ∨
      Vive.Source.StorageOp.group? k = some .reference := by decide +kernel
  have h : Deferred k := .inr (.inr t)
  rw [h.direct.ordinary]
  rcases all k t with hit | hit
  all_goals simp only [resolveOrdinaryOp,List.headD_cons,hit]
  all_goals conv => lhs; expose_reader
  all_goals dsimp only
  all_goals repeat' rw [dif_neg (h.avoids (by decide))]

end ViveProofs.CoreSyntax.StorageOp
