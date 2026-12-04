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

private theorem integer (h : Prefix "fp." k) : IntFn.parse? k = none := by
  cases found : IntFn.parse? k with
  | none => rfl
  | some fn =>
    rw [Integer.parse_iff.mp found] at h
    exfalso; cases fn <;> revert h <;> decide

private theorem lane (h : Prefix "fp." k) : IR.LaneOp.parse? k = none := by
  cases found : IR.LaneOp.parse? k with
  | none => rfl
  | some op =>
    rw [(IR.LaneOp.parse?_iff ..).mp found] at h
    exfalso; cases op <;> revert h <;> decide

theorem checked_iff (tag : Prefix "fp." key) :
    resolveOp p s (key::dst::args) = .ok op ↔ Meaning s key dst args op := by
  simp only [resolveOp,integer tag,lane tag,tag.starts,↓reduceIte,pure_bind,bind_pure,resolve_iff]

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (tag : Prefix "fp." key) (names : Names s) :
    resolveOp p s (key::dst::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-float-op") (key::dst::args) ∧ Meaning s key dst args op := by
  rw [checked_iff tag]
  have rule := r.category (ws := key::dst::args) (show floatOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names h),h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Floating
