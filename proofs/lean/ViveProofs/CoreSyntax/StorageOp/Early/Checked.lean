-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Early.Catalog
import ViveProofs.CoreSyntax.StorageOp.Early.Read
import ViveProofs.CoreSyntax.StorageOp.Resolver.Complete

/-! Every command of the paired storage-value grammar has
    an exact interpretation at slice lowering. The five primary
    forms require their expansion before operand resolution. -/
namespace ViveProofs.CoreSyntax.StorageOp.Early
open Vive.Core ExclusiveSlices
open Ebnf (Reference Accepts)

theorem primary (r : Reference md) (src : Accepts r.rules (.ref "storage-value") ws)
    (row : ln.words = ws ++ edge) :
    lowerLine records scope ids edits n d spans ln = .ok out ↔ Effect n spans ln out (ws ++ edge) := by
  have plain := separate (r.valueRules.form_iff.mp src) edge
  rw [←row] at plain ⊢
  exact lower_iff plain

theorem required (kind : Kind) : Check.resolveOp p s (kind.verb :: args) ≠ .ok op := by
  cases kind <;> intro h
  case fill =>
    have form := ((Buffer.checked_iff (k := "buffer.repeat") (by decide)).mp h).1
    exact form
  all_goals
    simp only [Kind.verb] at h
    rw [Arrays.checked_iff (by decide)] at h
    exact h

end ViveProofs.CoreSyntax.StorageOp.Early
