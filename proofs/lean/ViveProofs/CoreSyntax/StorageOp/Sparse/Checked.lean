-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Resolution
import ViveProofs.CoreSyntax.StorageOp.Sparse.Lexical
import ViveProofs.CoreSyntax.StorageOp.Routing
import ViveProofs.CoreSyntax.StorageOp.Nominals
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog

/-! The slots namespace in the top-level instruction resolver
    has the same complete meaning as its sparse operation reader. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core.Check (resolveOp resolveStorageOp)

theorem selected_iff (tag : Prefix "slots." k) :
    resolveStorageOp rs s (k::args) = .ok op ↔ Meaning rs s (k::args) op := by
  simp only [resolveStorageOp,List.headD_cons,tag.starts,↓reduceIte,bind_pure]
  exact resolve_iff

theorem checked_iff (tag : Prefix "slots." k) :
    resolveOp p s (k::args) = .ok op ↔ Meaning p.records s (k::args) op := by
  rw [Container.resolve (.inr tag)]
  exact selected_iff tag

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (tag : Prefix "slots." k) (names : Names s) (data : FieldsNamed p.records) :
    resolveOp p s (k::args) = .ok op ↔ Ebnf.Accepts g (.ref "storage-slot-op") (k::args) ∧
      Meaning p.records s (k::args) op := by
  rw [checked_iff tag]
  have rule := r.category (ws := k::args) (show slotOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names data h),h⟩,And.right⟩

theorem frontend_iff (r : Ebnf.StorageOp.Link g) (linked : Vive.Frontend.declarations ms = .ok out)
    (tag : Prefix "slots." k) (names : Names s) :
    resolveOp out.program s (k::args) = .ok op ↔ Ebnf.Accepts g (.ref "storage-slot-op") (k::args) ∧
      Meaning out.program.records s (k::args) op :=
  syntax_iff r tag names (fields linked)

end ViveProofs.CoreSyntax.StorageOp.Sparse
