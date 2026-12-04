-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Data.Meaning
import ViveProofs.CoreSyntax.StorageOp.Data.VariantTransfer

/-! Resolve each direct data command with the same lexical
    argument order, type requirements and returned IR. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (resolveOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

theorem checked_iff (h : Active dataOps key) :
    resolveOp p s (key::args) = .ok op ↔ Meaning p.records s (key::args) op := by
  inline_cases Meaning via Meaning.match_1 with h on key
  all_goals try simp only [←dup_iff (p := p),←drop_iff (p := p),←product_iff (p := p),←variant_iff (p := p),
    ←SystemOp.resolve_iff (p := p),SystemOp.reader]
  all_goals try rfl
  all_goals try simp only [pure_bind,refused_bind,require]
  all_goals simp only [Args.one,Args.two,Args.three,bind_iff,typed_iff,word_iff,host_iff,hostSlice_iff,
    pure,Except.pure,Except.ok.injEq,exists_and_left,exists_and_right,Prod.exists]
  all_goals simp [Role.valid,hostSlice_iff]

theorem tagged (h : Meaning rs s ws op) : Tagged dataOps ws := by
  prove_tagged Meaning via Meaning.match_1 with h on ws

end ViveProofs.CoreSyntax.StorageOp.Data
