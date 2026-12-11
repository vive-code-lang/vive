-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Floating.Resolution
import ViveProofs.CoreSyntax.StorageOp.Floating.Lexical
import ViveProofs.CoreSyntax.StorageOp.Container
import ViveProofs.CoreSyntax.StorageOp.Integer.Opcode
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog

/-! Floating commands with a destination go to the scalar
    resolver, which checks the complete list of arguments. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core
open Check (resolveOp)

theorem checked_iff (tag : Prefix "fp." key) :
    resolveOp p s (key::dst::args) = .ok op ↔ Meaning s key dst args op := by
  cases hit : Vive.Source.StorageOp.group? key with
  | none => simp only [resolveOp,List.headD_cons,hit,tag.starts,↓reduceIte,bind_pure,resolve_iff]
  | some group =>
    have selected := (catalogName hit).2.2.1.mpr (float_root tag.starts)
    simp only [resolveOp,List.headD_cons,hit,selected,resolve_iff]

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (tag : Prefix "fp." key) (names : Names s) :
    resolveOp p s (key::dst::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-float-op") (key::dst::args) ∧ Meaning s key dst args op := by
  rw [checked_iff tag]
  have rule := r.category (ws := key::dst::args) (show floatOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names h),h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Floating
