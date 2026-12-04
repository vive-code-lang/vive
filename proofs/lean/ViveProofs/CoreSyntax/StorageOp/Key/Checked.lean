-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Resolution
import ViveProofs.CoreSyntax.StorageOp.Key.Lexical
import ViveProofs.CoreSyntax.StorageOp.Key.Tags

/-! Acceptance at the top-level resolver for the entire
    fallback from structural keys to words and containers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key
open Vive.Core.Check (resolveOp)

theorem checked_iff (tag : Deferred key) :
    resolveOp p s (key::args) = .ok op ↔ Meaning p.records s (key::args) op := by
  rw [tag.reader,resolve_iff]

theorem read (h : Meaning p.records s ws op) : resolveOp p s ws = .ok op := by
  obtain ⟨_,_,rfl,tag⟩ := tagged h
  exact (checked_iff tag).mpr h

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (tag : Deferred key) (names : Names s) (fields : FieldsNamed p.records) :
    resolveOp p s (key::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-value") (key::args) ∧ Meaning p.records s (key::args) op := by
  rw [checked_iff tag,r.form_iff]
  exact ⟨fun h => ⟨lexical names fields h,h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Key
