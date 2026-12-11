-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Resolution
import ViveProofs.CoreSyntax.StorageOp.Buffer.Lexical
import ViveProofs.CoreSyntax.StorageOp.Buffer.Bulk
import ViveProofs.CoreSyntax.StorageOp.Routing
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog

/-! Connect the buffer operation's relational meaning to the
    instruction dispatcher and the maintained storage grammar. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer
open Vive.Core.Check (resolveOp resolveStorageOp)
open Header (bind_iff)

private theorem apart (h : Prefix "buffer." key) : key.startsWith "slots." = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨xs,orig⟩ := h.parts
  obtain ⟨ys,other⟩ := (Text.startsWith_iff ..).mp found
  have eq := orig.symm.trans other
  cases eq

theorem selected_iff (tag : Prefix "buffer." k) :
    resolveStorageOp rs s (k::args) = .ok op ↔ Meaning s (k::args) op ∧ Bulk rs s op := by
  unfold resolveStorageOp
  simp only [List.headD_cons,apart tag,Bool.false_eq_true,↓reduceIte,pure_bind]
  constructor
  · intro e
    obtain ⟨out,read,rest⟩ := bind_iff.mp e
    obtain ⟨yes,rfl⟩ := (bulk_iff ..).mp rest
    exact ⟨resolve_iff.mp read,yes⟩
  · rintro ⟨spec,enabled⟩
    exact bind_iff.mpr ⟨op,resolve_iff.mpr spec,(bulk_iff ..).mpr ⟨enabled,rfl⟩⟩

theorem checked_iff (tag : Prefix "buffer." k) :
    resolveOp p s (k::args) = .ok op ↔ Meaning s (k::args) op ∧ Bulk p.records s op := by
  rw [Container.resolve (.inl tag)]
  exact selected_iff tag

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (tag : Prefix "buffer." k) (names : Names s) :
    resolveOp p s (k::args) = .ok op ↔ Ebnf.Accepts g (.ref "storage-buffer-op") (k::args) ∧
      Meaning s (k::args) op ∧ Bulk p.records s op := by
  rw [checked_iff tag]
  have rule := r.category (ws := k::args) (show bufferOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names h.1),h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Buffer
